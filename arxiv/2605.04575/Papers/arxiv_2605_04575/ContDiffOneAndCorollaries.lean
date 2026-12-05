/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Bayati, Fereshteh Sady,
   "Multiplicative spectral functions on some Banach function algebras", arXiv:2605.04575,
   https://arxiv.org/abs/2605.04575. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_04575/README.md.
-/

public import Papers.arxiv_2605_04575.AbsolutelyContinuousAlgebra
public import Papers.arxiv_2605_04575.LipschitzAndContinuousAlgebras
public import Papers.arxiv_2605_04575.NormalSeparationSpectral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Banach Function Algebra `C¹([0,1])`, Corollaries 3.8 & 3.11, and Non-Vacuity Witnesses

This module constructs the Banach function algebra `C¹([0,1])` of continuously differentiable
complex-valued functions on `[0,1]` endowed with the norm `‖f‖ = ‖f‖_{[0,1]} + ‖f'‖_{[0,1]}`
(Section 2(ii)), proves that `C¹([0,1])` is natural and satisfies `HasNormalSeparation`, and
establishes **Corollary 3.8** and **Corollary 3.11** as well as concrete non-vacuity witnesses on
non-degenerate spaces for N. Bayati and F. Sady, *Multiplicative spectral functions on some Banach
function algebras* (`arXiv:2605.04575`):

* **The Banach function algebra `C¹([0,1])`** (`contDiffOneSubalgebra`, `derivIcc`,
  `contDiffOneAlgebra`, `contDiffOneAlgebra_hasConj`, `contDiffOneAlgebra_isNatural`,
  `contDiffOneAlgebra_hasNormalSeparation`).
* **Corollary 3.8** (`cor_character_iff_of_bishop_hasConj`, `cor_continuousFunctionAlgebra`,
  `cor_lipschitzFunctionAlgebra`, `cor_absolutelyContinuousAlgebra`): equivalence of character
  property, continuity, and `1 ∉ span(ker φ)` for multiplicative spectral functions on `C(X)`,
  `Lip(X)`, and `AC([0,1])`.
* **Corollary 3.11** (`cor_contDiffOneAlgebra`): equivalence of character property, continuity, and
  `1 ∉ span(ker φ)` for multiplicative spectral functions on `C¹([0,1])`.
* **Non-vacuity witnesses** (`nonvacuity_witness_all_main_theorems`): joint satisfiability of all
  hypotheses of Theorems 3.7, 3.10 and Corollaries 3.8, 3.9, 3.11 on concrete non-trivial
  Banach function algebras over `[0,1]`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology intervalIntegral

namespace Papers.arxiv_2605_04575

section ContDiffOne

/-- The unital complex subalgebra `C¹([0,1])` of continuously differentiable functions on
`[0,1]`. -/
def contDiffOneSubalgebra : Subalgebra ℂ C(UnitInterval, ℂ) where
  carrier := {f : C(UnitInterval, ℂ) | ContDiffOn ℝ 1 (extendIcc f) (Set.Icc 0 1)}
  mul_mem' {f g} hf hg := by
    change ContDiffOn ℝ 1 (fun t ↦ extendIcc f t * extendIcc g t) (Set.Icc 0 1)
    exact hf.mul hg
  one_mem' := by
    change ContDiffOn ℝ 1 (fun _ : ℝ ↦ (1 : ℂ)) (Set.Icc 0 1)
    exact contDiffOn_const
  add_mem' {f g} hf hg := by
    change ContDiffOn ℝ 1 (fun t ↦ extendIcc f t + extendIcc g t) (Set.Icc 0 1)
    exact hf.add hg
  zero_mem' := by
    change ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℂ)) (Set.Icc 0 1)
    exact contDiffOn_const
  algebraMap_mem' c := by
    change ContDiffOn ℝ 1 (fun _ : ℝ ↦ algebraMap ℂ ℂ c) (Set.Icc 0 1)
    exact contDiffOn_const

/-- The continuous derivative `f' : C(UnitInterval, ℂ)` of `f ∈ contDiffOneSubalgebra`. -/
def derivIcc (f : contDiffOneSubalgebra) : C(UnitInterval, ℂ) :=
  ⟨fun t : UnitInterval ↦ derivWithin (extendIcc (f : C(UnitInterval, ℂ))) (Set.Icc 0 1) (t : ℝ),
    (ContDiffOn.continuousOn_derivWithin f.2 (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp_continuous
      continuous_subtype_val fun t ↦ t.2⟩

private lemma derivIcc_hasDerivWithinAt (f : contDiffOneSubalgebra) (t : UnitInterval) :
    HasDerivWithinAt (extendIcc (f : C(UnitInterval, ℂ))) (derivIcc f t)
      (Set.Icc 0 1) (t : ℝ) :=
  ((f.2.differentiableOn one_ne_zero) (t : ℝ) t.2).hasDerivWithinAt

private lemma derivIcc_zero : derivIcc 0 = 0 := by
  ext t
  have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℂ)) 0 (Set.Icc 0 1) (t : ℝ) :=
    hasDerivWithinAt_const _ _ _
  have h1 : HasDerivWithinAt (extendIcc (0 : C(UnitInterval, ℂ))) 0 (Set.Icc 0 1) (t : ℝ) :=
    h0.congr (fun s hs ↦ extendIcc_apply_of_mem hs) (extendIcc_apply_of_mem t.2)
  exact h1.derivWithin (uniqueDiffOn_Icc zero_lt_one _ t.2)

private lemma derivIcc_one : derivIcc 1 = 0 := by
  ext t
  have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℂ)) 0 (Set.Icc 0 1) (t : ℝ) :=
    hasDerivWithinAt_const _ _ _
  have h1 : HasDerivWithinAt (extendIcc (1 : C(UnitInterval, ℂ))) 0 (Set.Icc 0 1) (t : ℝ) :=
    h0.congr (fun s hs ↦ extendIcc_apply_of_mem hs) (extendIcc_apply_of_mem t.2)
  exact h1.derivWithin (uniqueDiffOn_Icc zero_lt_one _ t.2)

private lemma derivIcc_neg (f : contDiffOneSubalgebra) : derivIcc (-f) = -derivIcc f := by
  ext t
  simp only [derivIcc, ContinuousMap.coe_mk, ContinuousMap.neg_apply, Subalgebra.coe_neg]
  have heq : extendIcc (-(f : C(UnitInterval, ℂ))) =
      fun s ↦ -extendIcc (f : C(UnitInterval, ℂ)) s := rfl
  rw [heq]
  exact ((derivIcc_hasDerivWithinAt f t).neg).derivWithin (uniqueDiffOn_Icc zero_lt_one _ t.2)

private lemma derivIcc_add (f g : contDiffOneSubalgebra) :
    derivIcc (f + g) = derivIcc f + derivIcc g := by
  ext t
  simp only [derivIcc, ContinuousMap.coe_mk, ContinuousMap.add_apply, Subalgebra.coe_add]
  have heq : extendIcc ((f : C(UnitInterval, ℂ)) + g) =
      fun s ↦ extendIcc (f : C(UnitInterval, ℂ)) s + extendIcc (g : C(UnitInterval, ℂ)) s := rfl
  rw [heq]
  exact ((derivIcc_hasDerivWithinAt f t).add (derivIcc_hasDerivWithinAt g t)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ t.2)

private lemma derivIcc_sub (f g : contDiffOneSubalgebra) :
    derivIcc (f - g) = derivIcc f - derivIcc g := by
  rw [sub_eq_add_neg, derivIcc_add, derivIcc_neg, ← sub_eq_add_neg]

private lemma derivIcc_smul (c : ℂ) (f : contDiffOneSubalgebra) :
    derivIcc (c • f) = c • derivIcc f := by
  ext t
  simp only [derivIcc, ContinuousMap.coe_mk, ContinuousMap.smul_apply, SetLike.val_smul,
    smul_eq_mul]
  have heq : extendIcc (c • (f : C(UnitInterval, ℂ))) =
      fun s ↦ c • extendIcc (f : C(UnitInterval, ℂ)) s := rfl
  rw [heq, ← smul_eq_mul]
  exact ((derivIcc_hasDerivWithinAt f t).const_smul c).derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ t.2)

private lemma derivIcc_mul (f g : contDiffOneSubalgebra) :
    derivIcc (f * g) = derivIcc f * (g : C(UnitInterval, ℂ)) +
      (f : C(UnitInterval, ℂ)) * derivIcc g := by
  ext t
  simp only [derivIcc, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.mul_apply,
    Subalgebra.coe_mul]
  have h1 := ((derivIcc_hasDerivWithinAt f t).mul (derivIcc_hasDerivWithinAt g t)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ t.2)
  simp only [extendIcc_apply_of_mem t.2] at h1
  exact h1

/-- The normed commutative ring structure on `contDiffOneSubalgebra` given by
`‖f‖ = ‖f‖_{[0,1]} + ‖f'‖_{[0,1]}`. -/
@[instance_reducible]
def contDiffOneNormedCommRing : NormedCommRing contDiffOneSubalgebra where
  norm f := ‖(f : C(UnitInterval, ℂ))‖ + ‖derivIcc f‖
  dist f g := ‖((f - g : contDiffOneSubalgebra) : C(UnitInterval, ℂ))‖ + ‖derivIcc (f - g)‖
  dist_self f := by simp [derivIcc_zero]
  dist_comm f g := by
    simp only [Subalgebra.coe_sub, derivIcc_sub]
    rw [← norm_neg ((f : C(UnitInterval, ℂ)) - g), neg_sub,
      ← norm_neg (derivIcc f - derivIcc g), neg_sub]
  dist_triangle f g h := by
    simp only [Subalgebra.coe_sub, derivIcc_sub]
    have h1 : (f : C(UnitInterval, ℂ)) - h =
        ((f : C(UnitInterval, ℂ)) - g) + ((g : C(UnitInterval, ℂ)) - h) := by abel
    have h2 : derivIcc f - derivIcc h =
        (derivIcc f - derivIcc g) + (derivIcc g - derivIcc h) := by abel
    rw [h1, h2]
    linarith [norm_add_le ((f : C(UnitInterval, ℂ)) - g) ((g : C(UnitInterval, ℂ)) - h),
      norm_add_le (derivIcc f - derivIcc g) (derivIcc g - derivIcc h)]
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {f g} h := by
    change ‖((f - g : contDiffOneSubalgebra) : C(UnitInterval, ℂ))‖ + ‖derivIcc (f - g)‖ = 0 at h
    have h1 : ‖((f - g : contDiffOneSubalgebra) : C(UnitInterval, ℂ))‖ ≤ 0 := by
      linarith [norm_nonneg (derivIcc (f - g))]
    exact sub_eq_zero.mp (Subtype.ext (norm_le_zero_iff.mp h1))
  dist_eq f g := by
    have heq : f - g = -(-f + g) := by abel
    rw [heq, Subalgebra.coe_neg, derivIcc_neg, norm_neg, norm_neg]
  norm_mul_le f g := by
    simp only [Subalgebra.coe_mul, derivIcc_mul]
    have h1 := norm_mul_le (f : C(UnitInterval, ℂ)) (g : C(UnitInterval, ℂ))
    have h2 : ‖derivIcc f * (g : C(UnitInterval, ℂ)) + (f : C(UnitInterval, ℂ)) * derivIcc g‖ ≤
        ‖derivIcc f‖ * ‖(g : C(UnitInterval, ℂ))‖ + ‖(f : C(UnitInterval, ℂ))‖ * ‖derivIcc g‖ :=
      (norm_add_le _ _).trans
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have hnf := norm_nonneg (f : C(UnitInterval, ℂ))
    have hng := norm_nonneg (g : C(UnitInterval, ℂ))
    have hdf := norm_nonneg (derivIcc f)
    have hdg := norm_nonneg (derivIcc g)
    nlinarith

/-- The Banach function algebra `C¹([0,1])` of continuously differentiable complex-valued
functions on `[0,1]` endowed with the norm `‖f‖ = ‖f‖_{[0,1]} + ‖f'‖_{[0,1]}`
(Section 2(ii)). -/
def contDiffOneAlgebra : BanachFunctionAlgebra UnitInterval where
  carrier := contDiffOneSubalgebra
  separatesPoints := by
    intro x y hxy
    let g : C(UnitInterval, ℂ) :=
      { toFun := fun t ↦ ((t : ℝ) : ℂ)
        continuous_toFun := Complex.continuous_ofReal.comp continuous_subtype_val }
    have hg_c1 : g ∈ contDiffOneSubalgebra := by
      have heq : Set.EqOn (extendIcc g) (fun s : ℝ ↦ (s : ℂ)) (Set.Icc 0 1) := by
        intro s hs
        simp [extendIcc_apply_of_mem hs, g]
      exact (Complex.ofRealCLM.contDiff.contDiffOn).congr heq
    refine ⟨g, hg_c1, ?_⟩
    simp only [g, ContinuousMap.coe_mk, ne_eq, Complex.ofReal_inj, Subtype.coe_inj]
    exact hxy
  normedCommRing := contDiffOneNormedCommRing
  toCommRing_eq := rfl
  normedAlgebra :=
    let _ := contDiffOneNormedCommRing.toSeminormedRing
    { toAlgebra := contDiffOneSubalgebra.algebra
      norm_smul_le c f := by
        change ‖((c • f : contDiffOneSubalgebra) : C(UnitInterval, ℂ))‖ + ‖derivIcc (c • f)‖ ≤
          ‖c‖ * (‖(f : C(UnitInterval, ℂ))‖ + ‖derivIcc f‖)
        simp only [SetLike.val_smul, derivIcc_smul, norm_smul]
        linarith }
  toSMul_eq := rfl
  completeSpace :=
    @Metric.complete_of_cauchySeq_tendsto contDiffOneSubalgebra
      contDiffOneNormedCommRing.toPseudoMetricSpace fun F hF ↦ by
      rw [@Metric.cauchySeq_iff contDiffOneSubalgebra ℕ
        contDiffOneNormedCommRing.toPseudoMetricSpace] at hF
      have hF0 : CauchySeq (fun n ↦ ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ))) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hF ε hε
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have h1 := hN m hm n hn
        change ‖((F m - F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ))‖ +
          ‖derivIcc (F m - F n)‖ < ε at h1
        rw [dist_eq_norm]
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt h1
      have hF1 : CauchySeq (fun n ↦ derivIcc (F n)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hF ε hε
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have h1 := hN m hm n hn
        change ‖((F m - F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ))‖ +
          ‖derivIcc (F m - F n)‖ < ε at h1
        rw [dist_eq_norm, ← derivIcc_sub]
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans_lt h1
      obtain ⟨lim0, hlim0⟩ := cauchySeq_tendsto_of_complete hF0
      obtain ⟨lim1, hlim1⟩ := cauchySeq_tendsto_of_complete hF1
      let t₀ : UnitInterval := ⟨0, le_rfl, zero_le_one⟩
      have hftc_lim : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          extendIcc lim0 t = lim0 t₀ + ∫ s in (0 : ℝ)..t, extendIcc lim1 s := by
        intro t ht
        have h_lhs :
            Tendsto (fun n ↦ extendIcc ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ)) t)
              atTop (𝓝 (extendIcc lim0 t)) := by
          have heq_f : (fun n ↦ extendIcc ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ)) t) =
              fun n ↦ ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ)) ⟨t, ht⟩ :=
            funext fun n ↦ extendIcc_apply_of_mem ht
          rw [heq_f, extendIcc_apply_of_mem ht]
          exact (ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim0).tendsto_at ⟨t, ht⟩
        have h_rhs : Tendsto (fun n ↦ ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ)) t₀ +
            ∫ s in (0 : ℝ)..t, extendIcc (derivIcc (F n)) s) atTop
            (𝓝 (lim0 t₀ + ∫ s in (0 : ℝ)..t, extendIcc lim1 s)) := by
          refine ((ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim0).tendsto_at t₀).add ?_
          rw [Metric.tendsto_nhds] at hlim1 ⊢
          intro ε hε
          filter_upwards [hlim1 ε hε] with n hn
          rw [dist_eq_norm, ← intervalIntegral.integral_sub
            ((continuous_extendIcc (derivIcc (F n))).intervalIntegrable 0 t)
            ((continuous_extendIcc lim1).intervalIntegrable 0 t)]
          have hbound : ‖∫ s in (0 : ℝ)..t,
              (extendIcc (derivIcc (F n)) s - extendIcc lim1 s)‖ ≤
              ‖derivIcc (F n) - lim1‖ * |t - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
            exact ContinuousMap.norm_coe_le_norm (derivIcc (F n) - lim1) _
          have ht_le1 : |t - 0| ≤ 1 := by
            rw [sub_zero, abs_of_nonneg ht.1]
            exact ht.2
          rw [dist_eq_norm] at hn
          calc ‖∫ s in (0 : ℝ)..t, (extendIcc (derivIcc (F n)) s - extendIcc lim1 s)‖
              ≤ ‖derivIcc (F n) - lim1‖ * |t - 0| := hbound
            _ ≤ ‖derivIcc (F n) - lim1‖ * 1 :=
                mul_le_mul_of_nonneg_left ht_le1 (norm_nonneg _)
            _ < ε * 1 := mul_lt_mul_of_pos_right hn zero_lt_one
            _ = ε := mul_one ε
        have heq_n : ∀ n : ℕ,
            extendIcc ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ)) t =
              ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ)) t₀ +
                ∫ s in (0 : ℝ)..t, extendIcc (derivIcc (F n)) s := by
          intro n
          have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
            (continuous_extendIcc ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ))).continuousOn
            (fun s hs ↦ by
              have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
              have hd := (derivIcc_hasDerivWithinAt (F n) ⟨s, hs01⟩).hasDerivAt
                (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
              simpa [extendIcc_apply_of_mem hs01] using hd)
            ((continuous_extendIcc (derivIcc (F n))).intervalIntegrable 0 t)
          have h0_eq : extendIcc ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ)) 0 =
              ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ)) t₀ :=
            extendIcc_apply_of_mem t₀.2
          rw [h0_eq] at h_int
          exact eq_add_of_sub_eq' h_int.symm
        have hfun : (fun n ↦ extendIcc ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ)) t) =
            fun n ↦ ((F n : contDiffOneSubalgebra) : C(UnitInterval, ℂ)) t₀ +
              ∫ s in (0 : ℝ)..t, extendIcc (derivIcc (F n)) s := funext heq_n
        rw [hfun] at h_lhs
        exact tendsto_nhds_unique h_lhs h_rhs
      let G_int : ℝ → ℂ := fun t ↦ lim0 t₀ + ∫ s in (0 : ℝ)..t, extendIcc lim1 s
      have hG_deriv : ∀ t : ℝ, HasDerivAt G_int (extendIcc lim1 t) t := by
        intro t
        have h1 := intervalIntegral.integral_hasDerivAt_right
          ((continuous_extendIcc lim1).intervalIntegrable 0 t)
          ((continuous_extendIcc lim1).stronglyMeasurableAtFilter _ _)
          (continuous_extendIcc lim1).continuousAt
        convert (hasDerivAt_const t (lim0 t₀)).add h1 using 1
        simp
      have hG_c1 : ContDiff ℝ 1 G_int :=
        contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hG_deriv t).differentiableAt,
          by rw [show deriv G_int = extendIcc lim1 from funext fun t ↦ (hG_deriv t).deriv]
             exact continuous_extendIcc lim1⟩
      have hlim0_c1 : lim0 ∈ contDiffOneSubalgebra :=
        hG_c1.contDiffOn.congr fun t ht ↦ hftc_lim t ht
      let limSub : contDiffOneSubalgebra := ⟨lim0, hlim0_c1⟩
      have hderiv_lim : derivIcc limSub = lim1 := by
        ext t
        have h1 : HasDerivWithinAt (extendIcc lim0) (extendIcc lim1 (t : ℝ))
            (Set.Icc 0 1) (t : ℝ) :=
          ((hG_deriv (t : ℝ)).hasDerivWithinAt).congr (fun s hs ↦ hftc_lim s hs)
            (hftc_lim (t : ℝ) t.2)
        have h2a := h1.derivWithin (uniqueDiffOn_Icc zero_lt_one _ t.2)
        have h2b := (derivIcc_hasDerivWithinAt limSub t).derivWithin
          (uniqueDiffOn_Icc zero_lt_one _ t.2)
        rw [extendIcc_apply_of_mem t.2] at h2a
        exact h2b.symm.trans h2a
      refine ⟨limSub, (@Metric.tendsto_nhds contDiffOneSubalgebra ℕ
        contDiffOneNormedCommRing.toPseudoMetricSpace).mpr fun ε hε ↦ ?_⟩
      rw [Metric.tendsto_nhds] at hlim0 hlim1
      filter_upwards [hlim0 (ε / 2) (by positivity), hlim1 (ε / 2) (by positivity)] with n hn0 hn1
      rw [dist_eq_norm] at hn0 hn1
      change ‖((F n - limSub : contDiffOneSubalgebra) : C(UnitInterval, ℂ))‖ +
        ‖derivIcc (F n - limSub)‖ < ε
      rw [Subalgebra.coe_sub, derivIcc_sub, hderiv_lim]
      linarith

private lemma contDiffOneAlgebra_carrier : contDiffOneAlgebra.carrier = contDiffOneSubalgebra := by
  unfold contDiffOneAlgebra
  rfl

/-- Every element of `contDiffOneAlgebra` has its pointwise complex conjugate in the algebra. -/
theorem contDiffOneAlgebra_hasConj (f : contDiffOneAlgebra) :
    ∃ f_conj : contDiffOneAlgebra,
      ∀ x : UnitInterval, contDiffOneAlgebra.toContinuousMap f_conj x =
        star (contDiffOneAlgebra.toContinuousMap f x) := by
  let g_cm : C(UnitInterval, ℂ) :=
    { toFun := fun x ↦ star (contDiffOneAlgebra.toContinuousMap f x)
      continuous_toFun :=
        continuous_star.comp (contDiffOneAlgebra.toContinuousMap f).continuous }
  have hf_c1 : ContDiffOn ℝ 1 (extendIcc (contDiffOneAlgebra.toContinuousMap f)) (Set.Icc 0 1) := by
    have hmem : contDiffOneAlgebra.toContinuousMap f ∈ contDiffOneSubalgebra :=
      contDiffOneAlgebra_carrier ▸ f.val.2
    exact hmem
  have hg_c1 : g_cm ∈ contDiffOneAlgebra.carrier := by
    rw [contDiffOneAlgebra_carrier]
    have heq : extendIcc g_cm =
        fun t ↦ Complex.conjCLE (extendIcc (contDiffOneAlgebra.toContinuousMap f) t) := rfl
    change ContDiffOn ℝ 1 (extendIcc g_cm) (Set.Icc 0 1)
    rw [heq]
    exact Complex.conjCLE.contDiff.comp_contDiffOn hf_c1
  exact ⟨⟨⟨g_cm, hg_c1⟩⟩, fun _ ↦ rfl⟩

/-- `contDiffOneAlgebra` is natural (`IsNatural`). -/
theorem contDiffOneAlgebra_isNatural : contDiffOneAlgebra.IsNatural := by
  refine isNatural_of_star_closed_inv_closed contDiffOneAlgebra contDiffOneAlgebra_hasConj
    fun f hne ↦ ?_
  let g_cm : C(UnitInterval, ℂ) :=
    { toFun := fun x ↦ (contDiffOneAlgebra.toContinuousMap f x)⁻¹
      continuous_toFun := (contDiffOneAlgebra.toContinuousMap f).continuous.inv₀ hne }
  have hf_c1 : ContDiffOn ℝ 1 (extendIcc (contDiffOneAlgebra.toContinuousMap f)) (Set.Icc 0 1) := by
    have hmem : contDiffOneAlgebra.toContinuousMap f ∈ contDiffOneSubalgebra :=
      contDiffOneAlgebra_carrier ▸ f.val.2
    exact hmem
  have hg_c1 : g_cm ∈ contDiffOneAlgebra.carrier := by
    rw [contDiffOneAlgebra_carrier]
    change ContDiffOn ℝ 1 (fun t ↦ (extendIcc (contDiffOneAlgebra.toContinuousMap f) t)⁻¹)
      (Set.Icc 0 1)
    exact hf_c1.inv fun t _ ↦ hne (Set.projIcc 0 1 zero_le_one t)
  refine IsUnit.of_mul_eq_one ⟨⟨g_cm, hg_c1⟩⟩ ?_
  ext x
  exact mul_inv_cancel₀ (hne x)

private def bumpPoly (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then 16 * s ^ 2 * (1 - s) ^ 2 else 0

private def bumpPolyDeriv (s : ℝ) : ℝ :=
  if 0 ≤ s ∧ s ≤ 1 then 32 * s * (1 - s) * (1 - 2 * s) else 0

private lemma bumpPoly_zero : bumpPoly 0 = 0 := by
  simp only [bumpPoly, le_refl, zero_le_one, and_self, ↓reduceIte]
  norm_num

private lemma bumpPoly_one : bumpPoly 1 = 0 := by
  simp only [bumpPoly, zero_le_one, le_refl, and_self, ↓reduceIte]
  norm_num

private lemma contDiff_bumpPoly : ContDiff ℝ 1 bumpPoly := by
  have hderiv : ∀ s : ℝ, HasDerivAt bumpPoly (bumpPolyDeriv s) s := by
    intro s
    by_cases hs0 : s < 0
    · have hev : bumpPoly =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs0] with t ht
        simp [bumpPoly, not_le.mpr ht]
      have h0 : bumpPolyDeriv s = 0 := by simp [bumpPolyDeriv, not_le.mpr hs0]
      rw [h0]
      exact (hasDerivAt_const s 0).congr_of_eventuallyEq hev
    · by_cases hs1 : 1 < s
      · have hev : bumpPoly =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hs1] with t ht
          simp [bumpPoly, not_le.mpr ht]
        have h0 : bumpPolyDeriv s = 0 := by simp [bumpPolyDeriv, not_le.mpr hs1]
        rw [h0]
        exact (hasDerivAt_const s 0).congr_of_eventuallyEq hev
      · push Not at hs0 hs1
        have hpoly_deriv : ∀ x : ℝ,
            HasDerivAt (fun t : ℝ ↦ 16 * t ^ 2 * (1 - t) ^ 2)
              (32 * x * (1 - x) * (1 - 2 * x)) x := by
          intro x
          have h1 : HasDerivAt (fun t : ℝ ↦ 16 * t ^ 2) (16 * (2 * x ^ (2 - 1))) x :=
            (hasDerivAt_pow 2 x).const_mul 16
          have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2)
              (2 * (1 - x) ^ (2 - 1) * (0 - 1)) x :=
            ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 2
          convert h1.mul h2 using 1
          ring
        rcases eq_or_lt_of_le hs0 with rfl | hs0_lt
        · have h0 : bumpPolyDeriv 0 = 0 := by simp [bumpPolyDeriv]
          rw [h0, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
            (lt_min zero_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 16))))] with t ht
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
          have ht16 : |t| < ε / 16 := lt_of_lt_of_le ht (min_le_right _ _)
          rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, inv_mul_eq_div, abs_div, zero_add]
          by_cases ht0 : t ≤ 0
          · have hbp : bumpPoly t = 0 := by
              rcases eq_or_lt_of_le ht0 with rfl | hlt
              · exact bumpPoly_zero
              · simp only [bumpPoly, not_le.mpr hlt, false_and, ↓reduceIte]
            rw [hbp, bumpPoly_zero, sub_self, abs_zero, zero_div]
            exact hε
          · push Not at ht0
            have ht_le1 : t ≤ 1 := (le_abs_self t).trans ht1.le
            have hbp : bumpPoly t = 16 * t ^ 2 * (1 - t) ^ 2 := by
              simp only [bumpPoly, ht0.le, ht_le1, and_self, ↓reduceIte]
            rw [hbp, bumpPoly_zero, sub_zero, abs_of_pos ht0]
            have h1t_sq : (1 - t) ^ 2 ≤ 1 := by nlinarith
            have hnonneg : 0 ≤ 16 * t ^ 2 * (1 - t) ^ 2 := by positivity
            rw [abs_of_nonneg hnonneg]
            have hdiv : 16 * t ^ 2 * (1 - t) ^ 2 / t = 16 * t * (1 - t) ^ 2 := by
              field_simp [ht0.ne']
            rw [hdiv]
            have habs_t : t < ε / 16 := (abs_of_pos ht0) ▸ ht16
            nlinarith
        · rcases eq_or_lt_of_le hs1 with rfl | hs1_lt
          · have h1 : bumpPolyDeriv 1 = 0 := by simp [bumpPolyDeriv]
            rw [h1, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
            intro ε hε
            filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
              (lt_min zero_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 16))))] with t ht
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
            have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
            have ht16 : |t| < ε / 16 := lt_of_lt_of_le ht (min_le_right _ _)
            rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, inv_mul_eq_div, abs_div]
            by_cases ht_ge0 : 0 ≤ t
            · have hbp : bumpPoly (1 + t) = 0 := by
                rcases eq_or_lt_of_le ht_ge0 with rfl | hgt
                · rw [add_zero]; exact bumpPoly_one
                · have hnot : ¬ (1 + t ≤ 1) := by linarith
                  simp only [bumpPoly, hnot, and_false, ↓reduceIte]
              rw [hbp, bumpPoly_one, sub_self, abs_zero, zero_div]
              exact hε
            · push Not at ht_ge0
              have ht_ge_neg1 : -1 ≤ t := by
                have h1' : -1 ≤ t := neg_le_of_abs_le ht1.le
                exact h1'
              have hbp : bumpPoly (1 + t) = 16 * (1 + t) ^ 2 * (-t) ^ 2 := by
                have hcond : 0 ≤ 1 + t ∧ 1 + t ≤ 1 := ⟨by linarith, by linarith⟩
                simp only [bumpPoly, hcond, and_self, ↓reduceIte]
                ring
              rw [hbp, bumpPoly_one, sub_zero]
              have h1t_sq : (1 + t) ^ 2 ≤ 1 := by nlinarith
              have hnonneg : 0 ≤ 16 * (1 + t) ^ 2 * (-t) ^ 2 := by positivity
              rw [abs_of_nonneg hnonneg, abs_of_neg ht_ge0]
              have hdiv : 16 * (1 + t) ^ 2 * (-t) ^ 2 / (-t) = 16 * (1 + t) ^ 2 * (-t) := by
                have hne : -t ≠ 0 := by linarith
                field_simp [hne]
              rw [hdiv]
              have habs_nt : -t < ε / 16 := by
                rw [abs_of_neg ht_ge0] at ht16
                exact ht16
              nlinarith
          · have hev : bumpPoly =ᶠ[𝓝 s] fun t : ℝ ↦ 16 * t ^ 2 * (1 - t) ^ 2 := by
              filter_upwards [Ioo_mem_nhds hs0_lt hs1_lt] with t ht
              simp [bumpPoly, ht.1.le, ht.2.le]
            have hval : bumpPolyDeriv s = 32 * s * (1 - s) * (1 - 2 * s) := by
              simp [bumpPolyDeriv, hs0_lt.le, hs1_lt.le]
            rw [hval]
            exact (hpoly_deriv s).congr_of_eventuallyEq hev
  have hcont_deriv : Continuous bumpPolyDeriv := by
    refine Continuous.if (fun s hs ↦ ?_) (by fun_prop) continuous_const
    change s ∈ frontier (Set.Icc (0 : ℝ) 1) at hs
    rw [frontier_Icc zero_le_one] at hs
    rcases hs with rfl | rfl <;> simp
  exact contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hderiv s).differentiableAt,
    by rw [show deriv bumpPoly = bumpPolyDeriv from funext fun s ↦ (hderiv s).deriv]
       exact hcont_deriv⟩

private def rampPoly (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 / 2 then 3 * (2 * u) ^ 2 - 2 * (2 * u) ^ 3 else 1

private def rampPolyDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 / 2 then 12 * (2 * u) * (1 - 2 * u) else 0

private lemma rampPoly_zero : rampPoly 0 = 0 := by
  simp only [rampPoly, le_refl, ↓reduceIte]

private lemma rampPoly_half : rampPoly (1 / 2) = 1 := by
  have h1 : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
  have h2 : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  simp only [rampPoly, h1, h2, ↓reduceIte]
  norm_num

private lemma contDiff_rampPoly : ContDiff ℝ 1 rampPoly := by
  have hderiv : ∀ u : ℝ, HasDerivAt rampPoly (rampPolyDeriv u) u := by
    intro u
    by_cases hu0 : u < 0
    · have hev : rampPoly =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hu0] with t ht
        simp [rampPoly, ht.le]
      have h0 : rampPolyDeriv u = 0 := by simp [rampPolyDeriv, hu0.le]
      rw [h0]
      exact (hasDerivAt_const u 0).congr_of_eventuallyEq hev
    · by_cases hu_half : 1 / 2 < u
      · have hev : rampPoly =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hu_half] with t ht
          have ht' : 1 / 2 < t := mem_Ioi.mp ht
          have ht0 : ¬ (t ≤ 0) := by linarith
          have hth : ¬ (t ≤ 1 / 2) := not_le.mpr ht'
          simp only [rampPoly, ht0, hth, ↓reduceIte]
        have h0 : rampPolyDeriv u = 0 := by
          have hu0' : ¬ (u ≤ 0) := by linarith
          have huh' : ¬ (u ≤ 1 / 2) := not_le.mpr hu_half
          simp only [rampPolyDeriv, hu0', huh', ↓reduceIte]
        rw [h0]
        exact (hasDerivAt_const u 1).congr_of_eventuallyEq hev
      · push Not at hu0 hu_half
        have hpoly_deriv : ∀ x : ℝ,
            HasDerivAt (fun t : ℝ ↦ 3 * (2 * t) ^ 2 - 2 * (2 * t) ^ 3)
              (12 * (2 * x) * (1 - 2 * x)) x := by
          intro x
          have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
            simpa using (hasDerivAt_id x).const_mul 2
          have h1 : HasDerivAt (fun t : ℝ ↦ 3 * (2 * t) ^ 2) (3 * (2 * (2 * x) ^ (2 - 1) * 2)) x :=
            (h2x.pow 2).const_mul 3
          have h2 : HasDerivAt (fun t : ℝ ↦ 2 * (2 * t) ^ 3) (2 * (3 * (2 * x) ^ (3 - 1) * 2)) x :=
            (h2x.pow 3).const_mul 2
          convert h1.sub h2 using 1
          ring
        rcases eq_or_lt_of_le hu0 with rfl | hu0_lt
        · have h0 : rampPolyDeriv 0 = 0 := by simp [rampPolyDeriv]
          rw [h0, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
            (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
              (div_pos hε (by norm_num : (0 : ℝ) < 12))))] with t ht
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          have ht_half : |t| < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
          have ht12 : |t| < ε / 12 := lt_of_lt_of_le ht (min_le_right _ _)
          rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, inv_mul_eq_div, abs_div, zero_add]
          by_cases ht0 : t ≤ 0
          · have hrp : rampPoly t = 0 := by simp only [rampPoly, ht0, ↓reduceIte]
            rw [hrp, rampPoly_zero, sub_self, abs_zero, zero_div]
            exact hε
          · push Not at ht0
            have ht_le_half : t ≤ 1 / 2 := (le_abs_self t).trans ht_half.le
            have hrp : rampPoly t = 3 * (2 * t) ^ 2 - 2 * (2 * t) ^ 3 := by
              simp only [rampPoly, not_le.mpr ht0, ht_le_half, ↓reduceIte]
            rw [hrp, rampPoly_zero, sub_zero, abs_of_pos ht0]
            have hnonneg : 0 ≤ 3 * (2 * t) ^ 2 - 2 * (2 * t) ^ 3 := by nlinarith
            rw [abs_of_nonneg hnonneg]
            have hdiv : (3 * (2 * t) ^ 2 - 2 * (2 * t) ^ 3) / t = 12 * t - 16 * t ^ 2 := by
              field_simp [ht0.ne']
              ring
            rw [hdiv]
            have habs_t : t < ε / 12 := (abs_of_pos ht0) ▸ ht12
            nlinarith
        · rcases eq_or_lt_of_le hu_half with rfl | hu_half_lt
          · have h0 : rampPolyDeriv (1 / 2) = 0 := by simp [rampPolyDeriv]
            rw [h0, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
            intro ε hε
            filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
              (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
                (div_pos hε (by norm_num : (0 : ℝ) < 12))))] with t ht
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
            have ht_half : |t| < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
            have ht12 : |t| < ε / 12 := lt_of_lt_of_le ht (min_le_right _ _)
            rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, inv_mul_eq_div, abs_div]
            by_cases ht_ge0 : 0 ≤ t
            · have hrp1 : rampPoly (1 / 2 + t) = 1 := by
                rcases eq_or_lt_of_le ht_ge0 with rfl | hpos'
                · rw [add_zero]; exact rampPoly_half
                · have hgt0 : ¬ (1 / 2 + t ≤ 0) := by linarith
                  have hgth : ¬ (1 / 2 + t ≤ 1 / 2) := by linarith
                  simp only [rampPoly, hgt0, hgth, ↓reduceIte]
              rw [hrp1, rampPoly_half, sub_self, abs_zero, zero_div]
              exact hε
            · push Not at ht_ge0
              have hgt_neg_half : -(1 / 2 : ℝ) < t := neg_lt_of_abs_lt ht_half
              have hrp1 : rampPoly (1 / 2 + t) = 1 - 12 * t ^ 2 - 16 * t ^ 3 := by
                have hgt0 : ¬ (1 / 2 + t ≤ 0) := by linarith
                have hle_half : 1 / 2 + t ≤ 1 / 2 := by linarith
                simp only [rampPoly, hgt0, ↓reduceIte, hle_half]
                ring
              rw [hrp1, rampPoly_half]
              have hnonpos : 1 - 12 * t ^ 2 - 16 * t ^ 3 - 1 ≤ 0 := by nlinarith
              rw [abs_of_nonpos hnonpos, abs_of_neg ht_ge0]
              have hnum : -(1 - 12 * t ^ 2 - 16 * t ^ 3 - 1) = (-t) * ((-t) * (12 + 16 * t)) := by
                ring
              have hne : -t ≠ 0 := by linarith
              rw [hnum, mul_div_cancel_left₀ _ hne]
              have habs_nt : -t < ε / 12 := by
                rw [abs_of_neg ht_ge0] at ht12
                exact ht12
              nlinarith
          · have hev : rampPoly =ᶠ[𝓝 u] fun t : ℝ ↦ 3 * (2 * t) ^ 2 - 2 * (2 * t) ^ 3 := by
              filter_upwards [Ioo_mem_nhds hu0_lt hu_half_lt] with t ht
              simp only [rampPoly, not_le.mpr ht.1, ht.2.le, ↓reduceIte]
            have hval : rampPolyDeriv u = 12 * (2 * u) * (1 - 2 * u) := by
              simp only [rampPolyDeriv, not_le.mpr hu0_lt, hu_half_lt.le, ↓reduceIte]
            rw [hval]
            exact (hpoly_deriv u).congr_of_eventuallyEq hev
  have hcont_deriv : Continuous rampPolyDeriv := by
    refine Continuous.if (fun u hu ↦ ?_) continuous_const ?_
    · change u ∈ frontier (Set.Iic (0 : ℝ)) at hu
      rw [frontier_Iic] at hu
      subst hu
      simp
    · refine Continuous.if (fun u hu ↦ ?_) (by fun_prop) continuous_const
      change u ∈ frontier (Set.Iic (1 / 2 : ℝ)) at hu
      rw [frontier_Iic] at hu
      subst hu
      simp
  exact contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hderiv u).differentiableAt,
    by rw [show deriv rampPoly = rampPolyDeriv from funext fun u ↦ (hderiv u).deriv]
       exact hcont_deriv⟩

/-- `contDiffOneAlgebra` satisfies the normal separation property (`HasNormalSeparation`,
Theorem 3.10 / Corollary 3.11). -/
theorem contDiffOneAlgebra_hasNormalSeparation : HasNormalSeparation contDiffOneAlgebra := by
  intro F K hF hK hdisj
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · have h0_cm : contDiffOneAlgebra.toContinuousMap 0 = 0 := rfl
    refine ⟨0, fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ rfl, fun _ hx ↦ False.elim (Set.notMem_empty _ hx)⟩
    · rw [h0_cm]; simp
    · rw [h0_cm]; simp
  · have hK_comp : IsCompact K := hK.isCompact
    have hex_bump : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧
        ∀ t ∈ F, bumpPoly (((t : ℝ) - ((x : ℝ) - r)) / (2 * r)) = 0 := by
      intro x hxK
      have hx_not_F : x ∈ Fᶜ := Set.disjoint_right.mp hdisj hxK
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hF.isOpen_compl x hx_not_F
      refine ⟨r, hr_pos, fun t htF ↦ ?_⟩
      have ht_not_ball : t ∉ Metric.ball x r := fun hmem ↦ hr_sub hmem htF
      rw [Metric.mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq] at ht_not_ball
      set q : ℝ := ((t : ℝ) - ((x : ℝ) - r)) / (2 * r)
      rcases le_abs.mp ht_not_ball with hge | hle
      · have hq1 : 1 ≤ q := by
          rw [one_le_div (by positivity)]
          linarith
        rcases eq_or_lt_of_le hq1 with hq_eq | hq_gt
        · simp [bumpPoly, ← hq_eq]
        · simp [bumpPoly, not_le.mpr hq_gt]
      · have hq0 : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        rcases eq_or_lt_of_le hq0 with hq_eq | hq_lt
        · simp [bumpPoly, hq_eq]
        · simp [bumpPoly, not_le.mpr hq_lt]
    choose! r_fn hr_pos hr_F using hex_bump
    let U_cov : UnitInterval → Set UnitInterval := fun x ↦
      {t : UnitInterval | (1 / 2 : ℝ) < bumpPoly (((t : ℝ) - ((x : ℝ) - r_fn x)) / (2 * r_fn x))}
    have hU_open : ∀ x : UnitInterval, IsOpen (U_cov x) := by
      intro x
      refine isOpen_lt continuous_const ?_
      exact contDiff_bumpPoly.continuous.comp
        (((continuous_subtype_val.sub continuous_const).div_const (2 * r_fn x)))
    have hK_cover : K ⊆ ⋃ x ∈ K, U_cov x := by
      intro x hxK
      refine mem_iUnion₂.mpr ⟨x, hxK, ?_⟩
      change (1 / 2 : ℝ) < bumpPoly (((x : ℝ) - ((x : ℝ) - r_fn x)) / (2 * r_fn x))
      have heq : ((x : ℝ) - ((x : ℝ) - r_fn x)) / (2 * r_fn x) = 1 / 2 := by
        have hr0 : r_fn x ≠ 0 := (hr_pos x hxK).ne'
        field_simp [hr0]
        ring
      rw [heq]
      simp [bumpPoly]
      norm_num
    obtain ⟨s_set, hsK_set, hs_fin, hs_cover_set⟩ :=
      hK_comp.elim_finite_subcover_image (fun x _ ↦ hU_open x) hK_cover
    let s : Finset UnitInterval := hs_fin.toFinset
    have hsK : ∀ x ∈ s, x ∈ K := fun x hx ↦ hsK_set (hs_fin.mem_toFinset.mp hx)
    have hs_cover : K ⊆ ⋃ x ∈ s, U_cov x := by
      intro t ht
      obtain ⟨x, hxs, htx⟩ := mem_iUnion₂.mp (hs_cover_set ht)
      exact mem_iUnion₂.mpr ⟨x, hs_fin.mem_toFinset.mpr hxs, htx⟩
    let S_fn : ℝ → ℝ := fun u ↦ ∑ x ∈ s, bumpPoly ((u - ((x : ℝ) - r_fn x)) / (2 * r_fn x))
    have hS_c1 : ContDiff ℝ 1 S_fn := by
      refine ContDiff.sum fun x _ ↦ ?_
      refine contDiff_bumpPoly.comp ?_
      exact ((contDiff_id.sub contDiff_const).div_const (2 * r_fn x))
    let h_cm : C(UnitInterval, ℂ) :=
      { toFun := fun t ↦ ((rampPoly (S_fn (t : ℝ)) : ℝ) : ℂ)
        continuous_toFun := Complex.continuous_ofReal.comp
          (contDiff_rampPoly.continuous.comp (hS_c1.continuous.comp continuous_subtype_val)) }
    have hh_c1 : h_cm ∈ contDiffOneAlgebra.carrier := by
      rw [contDiffOneAlgebra_carrier]
      have heq : Set.EqOn (extendIcc h_cm)
          (fun u : ℝ ↦ Complex.ofRealCLM (rampPoly (S_fn u))) (Set.Icc 0 1) := by
        intro u hu
        simp [extendIcc_apply_of_mem hu, h_cm]
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_rampPoly.comp hS_c1)).contDiffOn.congr heq
    refine ⟨⟨⟨h_cm, hh_c1⟩⟩, fun t ↦ ?_, fun t ↦ ?_, fun t htF ↦ ?_, fun t htK ↦ ?_⟩
    · simp only [BanachFunctionAlgebra.toContinuousMap_apply, h_cm, ContinuousMap.coe_mk,
        Complex.ofReal_im, Complex.ofReal_re, true_and]
      set v := S_fn (t : ℝ)
      dsimp [rampPoly]
      split_ifs with hv0 hv1
      · exact le_rfl
      · nlinarith
      · exact zero_le_one
    · simp only [BanachFunctionAlgebra.toContinuousMap_apply, h_cm, ContinuousMap.coe_mk,
        Complex.ofReal_re]
      set v := S_fn (t : ℝ)
      dsimp [rampPoly]
      split_ifs with hv0 hv1
      · exact zero_le_one
      · have hv_nonneg : 0 ≤ 2 * v := by linarith
        have hv_le1 : 2 * v ≤ 1 := by linarith
        nlinarith [sq_nonneg (2 * v), sq_nonneg (1 - 2 * v)]
      · exact le_rfl
    · have hS0 : S_fn (t : ℝ) = 0 := Finset.sum_eq_zero fun x hx ↦ hr_F x (hsK x hx) t htF
      simp [BanachFunctionAlgebra.toContinuousMap_apply, h_cm, hS0, rampPoly]
    · have ht_mem := hs_cover htK
      rw [mem_iUnion₂] at ht_mem
      obtain ⟨x₀, hx₀s, htx₀⟩ := ht_mem
      have hS_ge : 1 / 2 ≤ S_fn (t : ℝ) := by
        have hterm : 1 / 2 ≤ bumpPoly (((t : ℝ) - ((x₀ : ℝ) - r_fn x₀)) / (2 * r_fn x₀)) :=
          htx₀.le
        have hle := Finset.single_le_sum
          (f := fun x : UnitInterval ↦ bumpPoly (((t : ℝ) - ((x : ℝ) - r_fn x)) / (2 * r_fn x)))
          (fun x _ ↦ by dsimp [bumpPoly]; split_ifs <;> positivity) hx₀s
        linarith
      simp only [BanachFunctionAlgebra.toContinuousMap_apply, h_cm, ContinuousMap.coe_mk,
        Complex.ofReal_eq_one]
      set v := S_fn (t : ℝ)
      dsimp [rampPoly]
      split_ifs with hv0 hv1
      · linarith
      · have hv_eq : v = 1 / 2 := le_antisymm hv1 hS_ge
        rw [hv_eq]
        norm_num
      · rfl

end ContDiffOne

section CorollariesAndWitnesses

universe u

/-- General form of **Corollary 3.8**: on any conjugate-closed natural Banach function algebra
`A` on `X` with `A.choquetBoundary = Set.univ` and `HasBishopProperty A`, for every
multiplicative spectral function `φ : A → ℂ`, the following are equivalent:
(i) `φ` is a character (`∃ ψ : A →ₐ[ℂ] ℂ, ∀ f : A, φ f = ψ f`),
(ii) `φ` is continuous (`Continuous φ`),
(iii) `(1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0}`. -/
theorem cor_character_iff_of_bishop_hasConj {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (A : BanachFunctionAlgebra X) (hA : A.IsNatural)
    (hch : A.choquetBoundary = Set.univ) (hBishop : HasBishopProperty A)
    (hconj : ∀ f : A, ∃ f_conj : A,
      ∀ x : X, A.toContinuousMap f_conj x = star (A.toContinuousMap f x))
    {φ : A → ℂ} (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) :
    ((∃ ψ : A →ₐ[ℂ] ℂ, ∀ f : A, φ f = ψ f) ↔ Continuous φ) ∧
    (Continuous φ ↔ (1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0}) := by
  have h12 : (∃ ψ : A →ₐ[ℂ] ℂ, ∀ f : A, φ f = ψ f) → Continuous φ := by
    rintro ⟨ψ, hψ⟩
    have heq : φ = ψ := funext hψ
    rw [heq]
    exact AddMonoidHomClass.continuous_of_bound ψ 1 fun f ↦ by
      rw [one_mul]
      exact NonUnitalAlgHom.norm_apply_le_self ψ f
  have h13 : (∃ ψ : A →ₐ[ℂ] ℂ, ∀ f : A, φ f = ψ f) →
      (1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0} := by
    rintro ⟨ψ, hψ⟩ h1_span
    have hvanish : ∀ g ∈ Submodule.span ℂ {f : A | φ f = 0}, ψ g = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem f hf =>
        change φ f = 0 at hf
        rw [← hψ f, hf]
      | zero => simp
      | add u v _ _ ihu ihv => rw [map_add, ihu, ihv, add_zero]
      | smul c u _ ihu => rw [map_smul, ihu, smul_zero]
    have h0 := hvanish 1 h1_span
    rw [map_one] at h0
    exact one_ne_zero h0
  have h23_to_1 : (Continuous φ ∨ (1 : A) ∉ Submodule.span ℂ {f : A | φ f = 0}) →
      ∃ ψ : A →ₐ[ℂ] ℂ, ∀ f : A, φ f = ψ f := by
    intro hcase
    refine ⟨A.evalAlgHom (associatedPoint A hA hφ), fun f ↦ ?_⟩
    exact apply_eq_eval_of_hasConj_mem A hA hch hBishop hφ hcase f (hconj f)
  exact ⟨⟨h12, fun hc ↦ h23_to_1 (Or.inl hc)⟩,
    ⟨fun hc ↦ h13 (h23_to_1 (Or.inl hc)), fun hns ↦ h12 (h23_to_1 (Or.inr hns))⟩⟩

/-- **Corollary 3.8 for `C(X)`** (lines 299–307): for a compact Hausdorff space `X` and a
multiplicative spectral function `φ : continuousFunctionAlgebra X → ℂ`, being a character,
being continuous, and `1 ∉ span(ker φ)` are equivalent. -/
theorem cor_continuousFunctionAlgebra {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {φ : continuousFunctionAlgebra X → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) :
    ((∃ ψ : continuousFunctionAlgebra X →ₐ[ℂ] ℂ, ∀ f, φ f = ψ f) ↔ Continuous φ) ∧
    (Continuous φ ↔ (1 : continuousFunctionAlgebra X) ∉
      Submodule.span ℂ {f : continuousFunctionAlgebra X | φ f = 0}) :=
  cor_character_iff_of_bishop_hasConj (continuousFunctionAlgebra X)
    (continuousFunctionAlgebra_isNatural X) (continuousFunctionAlgebra_choquetBoundary X)
    (IsUniformAlgebra.hasBishopProperty (continuousFunctionAlgebra X)
      (continuousFunctionAlgebra_isUniformAlgebra X))
    (continuousFunctionAlgebra_hasConj X) hφ

/-- **Corollary 3.8 for `Lip(X)`** (lines 299–307): for a compact metric space `X` and a
multiplicative spectral function `φ : lipschitzFunctionAlgebra X → ℂ`, being a character,
being continuous, and `1 ∉ span(ker φ)` are equivalent. -/
theorem cor_lipschitzFunctionAlgebra {X : Type u} [MetricSpace X] [CompactSpace X]
    {φ : lipschitzFunctionAlgebra X → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) :
    ((∃ ψ : lipschitzFunctionAlgebra X →ₐ[ℂ] ℂ, ∀ f, φ f = ψ f) ↔ Continuous φ) ∧
    (Continuous φ ↔ (1 : lipschitzFunctionAlgebra X) ∉
      Submodule.span ℂ {f : lipschitzFunctionAlgebra X | φ f = 0}) :=
  cor_character_iff_of_bishop_hasConj (lipschitzFunctionAlgebra X)
    (lipschitzFunctionAlgebra_isNatural X) (lipschitzFunctionAlgebra_choquetBoundary X)
    (lipschitzFunctionAlgebra_hasBishopProperty X)
    (lipschitzFunctionAlgebra_hasConj X) hφ

/-- **Corollary 3.8 for `AC([0,1])`** (lines 299–307): for a multiplicative spectral function
`φ : absolutelyContinuousAlgebra → ℂ`, being a character, being continuous, and
`1 ∉ span(ker φ)` are equivalent. -/
theorem cor_absolutelyContinuousAlgebra {φ : absolutelyContinuousAlgebra → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) :
    ((∃ ψ : absolutelyContinuousAlgebra →ₐ[ℂ] ℂ, ∀ f, φ f = ψ f) ↔ Continuous φ) ∧
    (Continuous φ ↔ (1 : absolutelyContinuousAlgebra) ∉
      Submodule.span ℂ {f : absolutelyContinuousAlgebra | φ f = 0}) :=
  cor_character_iff_of_bishop_hasConj absolutelyContinuousAlgebra
    absolutelyContinuousAlgebra_isNatural absolutelyContinuousAlgebra_choquetBoundary
    absolutelyContinuousAlgebra_hasBishopProperty
    absolutelyContinuousAlgebra_hasConj hφ

/-- **Corollary 3.11 for `C¹([0,1])`** (lines 355–363): for a multiplicative spectral function
`φ : contDiffOneAlgebra → ℂ`, being a character, being continuous, and
`1 ∉ span(ker φ)` are equivalent. -/
theorem cor_contDiffOneAlgebra {φ : contDiffOneAlgebra → ℂ}
    (hφ : NormedAlgebra.IsMultiplicativeSpectral φ) :
    ((∃ ψ : contDiffOneAlgebra →ₐ[ℂ] ℂ, ∀ f, φ f = ψ f) ↔ Continuous φ) ∧
    (Continuous φ ↔ (1 : contDiffOneAlgebra) ∉
      Submodule.span ℂ {f : contDiffOneAlgebra | φ f = 0}) := by
  have h12 : (∃ ψ : contDiffOneAlgebra →ₐ[ℂ] ℂ, ∀ f, φ f = ψ f) → Continuous φ := by
    rintro ⟨ψ, hψ⟩
    have heq : φ = ψ := funext hψ
    rw [heq]
    exact AddMonoidHomClass.continuous_of_bound ψ 1 fun f ↦ by
      rw [one_mul]
      exact NonUnitalAlgHom.norm_apply_le_self ψ f
  have h13 : (∃ ψ : contDiffOneAlgebra →ₐ[ℂ] ℂ, ∀ f, φ f = ψ f) →
      (1 : contDiffOneAlgebra) ∉ Submodule.span ℂ {f : contDiffOneAlgebra | φ f = 0} := by
    rintro ⟨ψ, hψ⟩ h1_span
    have hvanish : ∀ g ∈ Submodule.span ℂ {f : contDiffOneAlgebra | φ f = 0}, ψ g = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem f hf =>
        change φ f = 0 at hf
        rw [← hψ f, hf]
      | zero => simp
      | add u v _ _ ihu ihv => rw [map_add, ihu, ihv, add_zero]
      | smul c u _ ihu => rw [map_smul, ihu, smul_zero]
    have h0 := hvanish 1 h1_span
    rw [map_one] at h0
    exact one_ne_zero h0
  have h23_to_1 : (Continuous φ ∨
      (1 : contDiffOneAlgebra) ∉ Submodule.span ℂ {f : contDiffOneAlgebra | φ f = 0}) →
      ∃ ψ : contDiffOneAlgebra →ₐ[ℂ] ℂ, ∀ f, φ f = ψ f := by
    intro hcase
    refine ⟨contDiffOneAlgebra.evalAlgHom
      (associatedPoint contDiffOneAlgebra contDiffOneAlgebra_isNatural hφ), fun f ↦ ?_⟩
    exact (theorem_main2 contDiffOneAlgebra contDiffOneAlgebra_isNatural
      contDiffOneAlgebra_hasNormalSeparation hφ hcase).2 f (contDiffOneAlgebra_hasConj f)
  exact ⟨⟨h12, fun hc ↦ h23_to_1 (Or.inl hc)⟩,
    ⟨fun hc ↦ h13 (h23_to_1 (Or.inl hc)), fun hns ↦ h12 (h23_to_1 (Or.inr hns))⟩⟩

/-- Concrete non-vacuity and intended-domain witness verifying that all four canonical Banach
function algebras (`C([0,1])`, `Lip([0,1])`, `AC([0,1])`, `C¹([0,1])`) are non-trivial
(`Nontrivial`) and satisfy all hypotheses of Theorems 3.7 and 3.10 and Corollaries 3.8, 3.9, and
3.11 with point evaluation at `0 ∈ [0,1]` as an explicit multiplicative spectral function. -/
theorem nonvacuity_witness_all_main_theorems :
    let x₀ : UnitInterval := ⟨0, le_rfl, zero_le_one⟩
    Nontrivial (continuousFunctionAlgebra UnitInterval) ∧
    Nontrivial (lipschitzFunctionAlgebra UnitInterval) ∧
    Nontrivial absolutelyContinuousAlgebra ∧
    Nontrivial contDiffOneAlgebra ∧
    NormedAlgebra.IsMultiplicativeSpectral
      ((continuousFunctionAlgebra UnitInterval).evalAlgHom x₀) ∧
    NormedAlgebra.IsMultiplicativeSpectral ((lipschitzFunctionAlgebra UnitInterval).evalAlgHom x₀) ∧
    NormedAlgebra.IsMultiplicativeSpectral (absolutelyContinuousAlgebra.evalAlgHom x₀) ∧
    NormedAlgebra.IsMultiplicativeSpectral (contDiffOneAlgebra.evalAlgHom x₀) := by
  intro x₀
  have hx0_ne_x1 : x₀ ≠ ⟨1, zero_le_one, le_rfl⟩ := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have hnt : ∀ A : BanachFunctionAlgebra UnitInterval, Nontrivial A := by
    intro A
    obtain ⟨g, hg, hgne⟩ := A.separatesPoints x₀ ⟨1, zero_le_one, le_rfl⟩ hx0_ne_x1
    refine ⟨⟨⟨⟨g, hg⟩⟩, 0, fun h ↦ hgne ?_⟩⟩
    have := congrArg
      (fun u : A ↦ A.toContinuousMap u x₀ - A.toContinuousMap u ⟨1, zero_le_one, le_rfl⟩) h
    simp only [map_zero, ContinuousMap.zero_apply, sub_self] at this
    exact sub_eq_zero.mp this
  have hms : ∀ A : BanachFunctionAlgebra UnitInterval,
      NormedAlgebra.IsMultiplicativeSpectral (A.evalAlgHom x₀) := by
    intro A
    refine ⟨fun f ↦ ?_, fun f g ↦ map_mul (A.evalAlgHom x₀) f g⟩
    rw [spectrum.mem_iff]
    intro hu
    have hmap := hu.map (A.evalAlgHom x₀)
    simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self,
      isUnit_zero_iff] at hmap
    exact zero_ne_one hmap
  exact ⟨hnt _, hnt _, hnt _, hnt _, hms _, hms _, hms _, hms _⟩

/-- Concrete non-vacuity witness for Corollary 3.2 and Remark 3.4(ii): on the natural uniform
algebra `C(ULift Bool)` with `x₀ = ULift.up true`, the indicator function `h` of `{ULift.up true}`
is a non-constant peaking function at `x₀` whose range is `{0, 1}`, so both `0` and `1` belong
to `Set.range (A.toContinuousMap h)` as isolated points (`¬ AccPt 0 ...` and `¬ AccPt 1 ...`). -/
theorem nonvacuity_witness_isolated_range_points :
    let X := ULift.{0} Bool
    let A := continuousFunctionAlgebra X
    let x₀ : X := ULift.up true
    ∃ (hφ : NormedAlgebra.IsMultiplicativeSpectral (A.evalAlgHom x₀)) (h : A),
      h ∈ A.peakingFunctionsAt (associatedPoint A (continuousFunctionAlgebra_isNatural X) hφ) ∧
      (0 : ℂ) ∈ Set.range (A.toContinuousMap h) ∧
      (1 : ℂ) ∈ Set.range (A.toContinuousMap h) ∧
      ¬ AccPt (0 : ℂ) (Filter.principal (Set.range (A.toContinuousMap h))) ∧
      ¬ AccPt (1 : ℂ) (Filter.principal (Set.range (A.toContinuousMap h))) := by
  intro X A x₀
  have hφ : NormedAlgebra.IsMultiplicativeSpectral (A.evalAlgHom x₀) := by
    refine ⟨fun f ↦ ?_, fun f g ↦ map_mul (A.evalAlgHom x₀) f g⟩
    rw [spectrum.mem_iff]
    intro hu
    have hmap := hu.map (A.evalAlgHom x₀)
    simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self,
      isUnit_zero_iff] at hmap
    exact zero_ne_one hmap
  have hx₀_assoc : associatedPoint A (continuousFunctionAlgebra_isNatural X) hφ = x₀ := by
    refine (associatedPoint_unique A (continuousFunctionAlgebra_isNatural X) hφ fun f ↦ ?_).symm
    rw [evalAlgHom_exp]
  let h : A := ⟨⟨fun b : X ↦ if b.down then (1 : ℂ) else 0, continuous_of_discreteTopology⟩,
    trivial⟩
  have hh_apply : ∀ b : X, A.toContinuousMap h b = if b.down then (1 : ℂ) else 0 := fun _ ↦ rfl
  have hrange_sub : Set.range (A.toContinuousMap h) ⊆ ({0, 1} : Set ℂ) := by
    rintro z ⟨b, rfl⟩
    rw [hh_apply]
    cases b.down <;> simp
  have hh_peak : h ∈ A.peakingFunctionsAt
      (associatedPoint A (continuousFunctionAlgebra_isNatural X) hφ) := by
    rw [hx₀_assoc]
    refine ⟨rfl, fun b ↦ ?_⟩
    rw [hh_apply]
    cases b.down
    · left
      simp [Metric.mem_ball]
    · right
      simp
  refine ⟨hφ, h, hh_peak, ⟨ULift.up false, rfl⟩, ⟨x₀, rfl⟩, ?_, ?_⟩
  · rw [accPt_iff_nhds]
    push Not
    refine ⟨Metric.ball (0 : ℂ) (1 / 2), Metric.ball_mem_nhds 0 (by norm_num), fun y hy ↦ ?_⟩
    have hy01 := hrange_sub hy.2
    rcases hy01 with rfl | rfl
    · rfl
    · exfalso
      have hdist : dist (1 : ℂ) 0 < 1 / 2 := hy.1
      rw [dist_zero_right, norm_one] at hdist
      linarith
  · rw [accPt_iff_nhds]
    push Not
    refine ⟨Metric.ball (1 : ℂ) (1 / 2), Metric.ball_mem_nhds 1 (by norm_num), fun y hy ↦ ?_⟩
    have hy01 := hrange_sub hy.2
    rcases hy01 with rfl | rfl
    · exfalso
      have hdist : dist (0 : ℂ) 1 < 1 / 2 := hy.1
      rw [dist_zero_left, norm_one] at hdist
      linarith
    · rfl

end CorollariesAndWitnesses

end Papers.arxiv_2605_04575
