module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17553.Optimality

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Breakpoint Differentiation, Nonlinear-Parameter Gradient, and Stationarity Witness (Section 2)

Formalization of the breakpoint differentiation and stationarity remarks from Section 2
(`arXiv:2610.17553v1`, lines 410–447) under standard Lean axioms:

* Derivative of weighted Dirichlet energy with respect to an interior breakpoint `b j`
  (`hasDerivAt_dirichletEnergy_breakpoint`).
* Partial and Fréchet gradients `∇_b F(c, b)` (`hasDerivAt_ritzParamObj_coordB`,
  `hasFDerivAt_ritzParamObj_b`).
* Inactive-neuron degeneracy (`gradB_eq_zero_of_coeff_eq_zero`,
  `paramReLU_update_eq_of_coeff_eq_zero`), cubic splitting identity
  (`cubic_linearization_identity`), and a joint non-vacuity witness
  for `isStationaryParams` (`linearStationaryParams_exists`).

## Source correspondence

`main.tex` (Section 2, lines 410–447): `\label{cps_ode}`,
`\label{linearization}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2610_17553

local instance instIsFiniteMeasureIooUnitBrk :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma iInt_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma iInt_congr_ae {g h : ℝ → ℝ} (hgh : g =ᵐ[μ₀] h) :
    ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, h x := by
  rw [iInt_eq, iInt_eq]; exact integral_congr_ae hgh

private lemma ii_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable g volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg

private lemma memLp_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    MemLp (fun x ↦ g x * h x) ⊤ μ₀ := by
  refine MemLp.of_bound (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (‖hg.toLp g‖ * ‖hh.toLp h‖) ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g),
    Lp.ae_norm_le_norm_top (hh.toLp h)] with x hgx hhx hg_le hh_le
  rw [hgx, Real.norm_eq_abs] at hg_le; rw [hhx, Real.norm_eq_abs] at hh_le
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hg_le hh_le (abs_nonneg _) (norm_nonneg _)

private lemma memLp_top_pow {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) :
    ∀ k : ℕ, MemLp (fun x ↦ g x ^ k) ⊤ μ₀
  | 0 => by simpa only [pow_zero] using memLp_const (1 : ℝ)
  | k + 1 => by simpa only [pow_succ'] using memLp_top_mul hg (memLp_top_pow hg k)

private lemma continuous_memLp_top {g : ℝ → ℝ} (hg : Continuous g) : MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C <| (ae_restrict_mem measurableSet_Ioo).mono
    fun _ hx ↦ hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

private lemma ii_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀)
    (hh : IntegrableOn h (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 := by
  refine ii_Ioo (hh.bdd_mul hg.aestronglyMeasurable (c := ‖hg.toLp g‖) ?_)
  filter_upwards [hg.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g)] with x hgx hle
  rwa [← hgx]

private lemma ii_val_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 :=
  ii_Ioo ((memLp_top_mul hg hh).integrable le_top)

private lemma ii_grad_mul {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (u v : H1Unit) :
    IntervalIntegrable (fun x ↦ g x * (TauCeti.W1p.gradient u x * TauCeti.W1p.gradient v x))
      volume 0 1 := ii_top_mul hg
  ((Lp.memLp (TauCeti.W1p.gradient u)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient v)))

private lemma ii_grad_sq {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (z : H1Unit) :
    IntervalIntegrable (fun x ↦ g x * (TauCeti.W1p.gradient z x) ^ 2) volume 0 1 := by
  simpa only [sq] using ii_grad_mul hg z z

private lemma ii_ritzEnergy {a r₁ r₂ : ℝ → ℝ} (ha : MemLp a ⊤ μ₀) (hr₁ : MemLp r₁ ⊤ μ₀)
    (hr₂ : MemLp r₂ ⊤ μ₀) (z : H1Unit) :
    IntervalIntegrable (fun x ↦ a x * (TauCeti.W1p.gradient z x) ^ 2 +
      (1 / 2 : ℝ) * r₁ x * (TauCeti.W1p.value z x) ^ 4 +
      r₂ x * (TauCeti.W1p.value z x) ^ 2) volume 0 1 :=
  ((ii_grad_sq ha z).add (by simpa only [mul_assoc] using
    (ii_val_mul hr₁ (memLp_top_pow (memLp_value_top z) 4)).const_mul (1 / 2 : ℝ))).add
    (ii_val_mul hr₂ (memLp_top_pow (memLp_value_top z) 2))

/-! ### 1. Variable-Limit Integrals, Updated Knot Vectors, and Cell Decomposition -/

private lemma hasDerivAt_integral_right_of_continuousAt {g : ℝ → ℝ} {x₁ x₂ x₀ : ℝ}
    (hg : IntervalIntegrable g volume x₁ x₂) (hx₀ : x₀ ∈ Set.Ioo x₁ x₂)
    (hcont : ContinuousAt g x₀) :
    HasDerivAt (fun u ↦ ∫ x in x₁..u, g x) (g x₀) x₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ' := min δ (min (x₀ - x₁) (x₂ - x₀))
  have hδ' : 0 < δ' := lt_min hδ (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
  filter_upwards [Metric.ball_mem_nhds x₀ hδ'] with u hu
  have hux : |u - x₀| < δ' := by simpa [Real.dist_eq] using hu
  have hux_bounds : u ∈ Set.Icc x₁ x₂ := by
    have h1 := (abs_lt.mp (hux.trans_le (min_le_right _ _))).1
    have h2 := (abs_lt.mp (hux.trans_le (min_le_right _ _))).2
    have h1' := lt_min_iff.mp (by linarith : -(u - x₀) < min (x₀ - x₁) (x₂ - x₀))
    have h2' := lt_min_iff.mp (by linarith : u - x₀ < min (x₀ - x₁) (x₂ - x₀))
    exact ⟨by linarith [h1'.1], by linarith [h2'.2]⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hx₀.1.le hx₀.2.le)))
    (hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hx₀.1.le hx₀.2.le)
      (Set.mem_uIcc_of_le hux_bounds.1 hux_bounds.2)))
  have hcst : (u - x₀) • g x₀ = ∫ _ in x₀..u, g x₀ := by simp
  rw [← hadj, add_sub_cancel_left, hcst,
    ← intervalIntegral.integral_sub (hg.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le hx₀.1.le hx₀.2.le) (Set.mem_uIcc_of_le hux_bounds.1 hux_bounds.2)))
      intervalIntegrable_const, Real.norm_eq_abs, Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (C := (ε : ℝ))
    (f := fun x ↦ g x - g x₀) fun x hx ↦ ?_
  have hxx : |x - x₀| < δ :=
    (Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hx)).trans_lt
      (hux.trans_le (min_le_left _ _))
  exact (hball (by simpa [Real.dist_eq] using hxx)).le

private lemma hasDerivAt_integral_left_of_continuousAt {g : ℝ → ℝ} {x₁ x₂ x₀ : ℝ}
    (hg : IntervalIntegrable g volume x₁ x₂) (hx₀ : x₀ ∈ Set.Ioo x₁ x₂)
    (hcont : ContinuousAt g x₀) :
    HasDerivAt (fun u ↦ ∫ x in u..x₂, g x) (-g x₀) x₀ := by
  have h := (hasDerivAt_const x₀ (∫ x in x₁..x₂, g x)).sub
    (hasDerivAt_integral_right_of_continuousAt hg hx₀ hcont)
  have hev : (fun u ↦ ∫ x in u..x₂, g x) =ᶠ[𝓝 x₀]
      fun u ↦ (∫ x in x₁..x₂, g x) - ∫ x in x₁..u, g x := by
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with u hu
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hu.1.le hu.2.le)))
      (hg.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hu.1.le hu.2.le)))
    linarith
  exact (h.congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma mkKnotVec_update {n : ℕ} (b : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    mkKnotVec (Function.update b j t) = Function.update (mkKnotVec b) j.castSucc.succ t := by
  ext k
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ k
  · rw [mkKnotVec_zero, Function.update_of_ne (Fin.succ_ne_zero _).symm, mkKnotVec_zero]
  · obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · rw [mkKnotVec_interior]
      by_cases hm : m = j
      · subst hm; simp
      · have hne : m.castSucc.succ ≠ j.castSucc.succ := fun h ↦
          hm (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Function.update_of_ne hm, Function.update_of_ne hne, mkKnotVec_interior]
    · rw [Fin.succ_last, mkKnotVec_last, ← Fin.succ_last,
        Function.update_of_ne (Fin.ne_of_gt (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last j))),
        Fin.succ_last, mkKnotVec_last]

private lemma isStrictIntervalSubdivision_mkKnotVec_update {n : ℕ} {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (j : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ioo (mkKnotVec b j.castSucc.castSucc) (mkKnotVec b j.succ.succ)) :
    Order.IsStrictIntervalSubdivision (mkKnotVec (Function.update b j t)) 0 1 := by
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨fun p q hpq ↦ ?_, mkKnotVec_zero _, mkKnotVec_last _⟩
  rw [mkKnotVec_update]
  by_cases hp : p = j.castSucc.succ
  · subst hp
    rw [Function.update_self, Function.update_of_ne hpq.ne']
    have hle : j.succ.succ ≤ q := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_succ]
      rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hpq; omega
    exact ht.2.trans_le (hb.isIntervalSubdivision.monotone hle)
  · by_cases hq : q = j.castSucc.succ
    · subst hq
      rw [Function.update_self, Function.update_of_ne hp]
      have hle : p ≤ j.castSucc.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_castSucc]
        rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hpq; omega
      exact (hb.isIntervalSubdivision.monotone hle).trans_lt ht.1
    · rw [Function.update_of_ne hp, Function.update_of_ne hq]; exact hb.strictMono hpq

private lemma integral_eq_sum_cells {n : ℕ} {k : Fin (n + 2) → ℝ}
    (hk : Order.IsStrictIntervalSubdivision k 0 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ x in (0 : ℝ)..1, g x =
      ∑ m : Fin (n + 1), ∫ x in (k m.castSucc)..(k m.succ), g x := by
  have hprefix : ∀ r : Fin (n + 2),
      ∫ x in (k 0)..(k r), g x =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.castSucc < r),
          ∫ x in (k m.castSucc)..(k m.succ), g x := by
    intro r; induction r using Fin.induction with
    | zero =>
      rw [intervalIntegral.integral_same]
      have hemp : Finset.univ.filter (fun m : Fin (n + 1) ↦ m.castSucc < 0) = ∅ := by
        ext m; simp
      rw [hemp, Finset.sum_empty]
    | succ m ih =>
      have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < m.succ) =
          insert m (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.castSucc < m.castSucc)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
        omega
      have hk0 : k 0 = 0 := hk.isIntervalSubdivision.apply_zero
      have hkm1 : k m.castSucc ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hk0 ▸ hk.isIntervalSubdivision.monotone (Fin.zero_le _),
         hk.isIntervalSubdivision.apply_last ▸ hk.isIntervalSubdivision.monotone (Fin.le_last _)⟩
      have hkm2 : k m.succ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hk0 ▸ hk.isIntervalSubdivision.monotone (Fin.zero_le _),
         hk.isIntervalSubdivision.apply_last ▸ hk.isIntervalSubdivision.monotone (Fin.le_last _)⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (a := k 0) (b := k m.castSucc) (c := k m.succ)
        (hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (hk0 ▸ le_rfl) (hk0 ▸ zero_le_one))
          (Set.mem_uIcc_of_le hkm1.1 hkm1.2)))
        (hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hkm1.1 hkm1.2)
          (Set.mem_uIcc_of_le hkm2.1 hkm2.2)))
      rw [← hadj, ih, hfilt, Finset.sum_insert (by simp), add_comm]
  have hlast := hprefix (Fin.last (n + 1))
  rw [hk.isIntervalSubdivision.apply_zero, hk.isIntervalSubdivision.apply_last] at hlast
  rw [hlast]; congr 1; ext m
  simp [Fin.castSucc_lt_last]

/-! ### 2. Breakpoint Differentiation and Full Breakpoint Gradient -/

/-- Partial derivative of the weighted Dirichlet energy `∫₀¹ a(x) u'(x)² dx` with respect to an
interior breakpoint `b j`, equal to `-2 c_{j+1} a(b_j) u'(b_j)`. -/
theorem hasDerivAt_dirichletEnergy_breakpoint {n : ℕ} {a : ℝ → ℝ}
    (ha : IntegrableOn a (Set.Ioo (0 : ℝ) 1) volume)
    (α : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (j : Fin n)
    (ha_cont : ContinuousAt a (b j)) :
    HasDerivAt
      (fun t ↦ ∫ x in (0 : ℝ)..1,
        a x * (TauCeti.W1p.gradient (paramReLU α c (Function.update b j t)) x) ^ 2)
      (-2 * c j.succ * a (b j) * interiorLeftRightSlope c j) (b j) := by
  let xm := mkKnotVec b j.castSucc.castSucc; let xp := mkKnotVec b j.succ.succ
  have hxm : xm < b j := by
    have hlt := hb.strictMono (Fin.castSucc_lt_succ (i := j.castSucc))
    rwa [mkKnotVec_interior] at hlt
  have hxp : b j < xp := by
    have hlt := hb.strictMono (Fin.castSucc_lt_succ (i := j.succ))
    rwa [← Fin.succ_castSucc, mkKnotVec_interior] at hlt
  have hxm0 : 0 ≤ xm :=
    hb.isIntervalSubdivision.apply_zero ▸ hb.isIntervalSubdivision.monotone (Fin.zero_le _)
  have hxp1 : xp ≤ 1 :=
    hb.isIntervalSubdivision.apply_last ▸ hb.isIntervalSubdivision.monotone (Fin.le_last _)
  have ha_ii : IntervalIntegrable a volume 0 1 := ii_Ioo ha
  let S (m : Fin (n + 1)) : ℝ := ∑ i ∈ Finset.univ.filter (· ≤ m), c i
  let outer (t : ℝ) : ℝ := ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦
    m ≠ j.castSucc ∧ m ≠ j.succ), (S m) ^ 2 *
      ∫ x in (mkKnotVec (Function.update b j t) m.castSucc)..
        (mkKnotVec (Function.update b j t) m.succ), a x
  have houter_const : outer = fun _ ↦ outer (b j) := by
    ext t; dsimp only [outer]; rw [Function.update_eq_self]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hm2⟩ := (Finset.mem_filter.mp hm).2
    have hne1 : m.castSucc ≠ j.castSucc.succ := fun h ↦
      hm2 (Fin.ext (by simpa using congrArg Fin.val h))
    have hne2 : m.succ ≠ j.castSucc.succ := fun h ↦
      hm1 (Fin.ext (by simpa using congrArg Fin.val h))
    rw [mkKnotVec_update, Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hev : (fun t ↦ ∫ x in (0 : ℝ)..1,
      a x * (TauCeti.W1p.gradient (paramReLU α c (Function.update b j t)) x) ^ 2) =ᶠ[𝓝 (b j)]
      fun t ↦ outer t + (S j.castSucc) ^ 2 * (∫ x in xm..t, a x) +
        (S j.succ) ^ 2 * (∫ x in t..xp, a x) := by
    filter_upwards [Ioo_mem_nhds hxm hxp] with t ht
    have hbt := isStrictIntervalSubdivision_mkKnotVec_update hb j ht
    let kt := mkKnotVec (Function.update b j t)
    have hcell_eq : ∀ m : Fin (n + 1),
        ∫ x in (kt m.castSucc)..(kt m.succ),
          a x * (TauCeti.W1p.gradient (paramReLU α c (Function.update b j t)) x) ^ 2 =
        (S m) ^ 2 * ∫ x in (kt m.castSucc)..(kt m.succ), a x := fun m ↦ by
      have hae : (fun x ↦ a x *
          (TauCeti.W1p.gradient (paramReLU α c (Function.update b j t)) x) ^ 2) =ᵐ[
          volume.restrict (Set.Ioo (kt m.castSucc) (kt m.succ))]
          fun x ↦ (S m) ^ 2 * a x := by
        have hsub_Ioo : Set.Ioo (kt m.castSucc) (kt m.succ) ⊆ Set.Ioo 0 1 :=
          Set.Ioo_subset_Ioo
            (hbt.isIntervalSubdivision.apply_zero ▸
              hbt.isIntervalSubdivision.monotone (Fin.zero_le _))
            (hbt.isIntervalSubdivision.apply_last ▸
              hbt.isIntervalSubdivision.monotone (Fin.le_last _))
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo
          (gradient_paramReLU_ae_eq hbt α c), ae_restrict_mem measurableSet_Ioo]
          with x hgx hxIoo
        have hsum : ∑ i : Fin (n + 1), c i * heavisideFull (Function.update b j t) i x = S m := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ m)]
          have h1 : ∑ i ∈ Finset.univ.filter (· ≤ m),
              c i * heavisideFull (Function.update b j t) i x = S m :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hle := hbt.isIntervalSubdivision.monotone
                (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_filter.mp hi).2)
              rw [heavisideFull_apply, heaviside_of_pos (sub_pos.mpr (hle.trans_lt hxIoo.1)),
                mul_one]
          have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ≤ m),
              c i * heavisideFull (Function.update b j t) i x = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hle : m.succ ≤ i.castSucc := by
                rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
                exact lt_of_not_ge (Finset.mem_filter.mp hi).2
              rw [heavisideFull_apply,
                heaviside_of_neg
                  (sub_neg.mpr (hxIoo.2.trans_le (hbt.isIntervalSubdivision.monotone hle))),
                mul_zero]
          rw [h1, h2, add_zero]
        rw [hgx, hsum]; ring
      rw [intervalIntegral.integral_of_le
          (hbt.isIntervalSubdivision.monotone (Fin.castSucc_le_succ m)),
        integral_Ioc_eq_integral_Ioo, integral_congr_ae hae, integral_const_mul,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le
          (hbt.isIntervalSubdivision.monotone (Fin.castSucc_le_succ m))]
    have hint_tot : IntervalIntegrable (fun x ↦
        a x * (TauCeti.W1p.gradient (paramReLU α c (Function.update b j t)) x) ^ 2) volume 0 1 := by
      have hae : (fun x ↦ a x *
          (TauCeti.W1p.gradient (paramReLU α c (Function.update b j t)) x) ^ 2) =ᵐ[μ₀]
          fun x ↦
            a x * (∑ i : Fin (n + 1), c i * heavisideFull (Function.update b j t) i x) ^ 2 := by
        filter_upwards [gradient_paramReLU_ae_eq hbt α c] with x hx; rw [hx]
      refine (ii_top_mul (memLp_top_pow (MemLp.of_bound
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          ((measurable_heavisideFull (Function.update b j t) i).const_mul _).aestronglyMeasurable)
        (∑ i : Fin (n + 1), |c i|) (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (heavisideFull_nonneg (Function.update b j t) i x)]
          exact (mul_le_mul_of_nonneg_left (heavisideFull_le_one (Function.update b j t) i x)
            (abs_nonneg (c i))).trans_eq (mul_one _))) 2) ha).congr_ae ?_
      rw [Set.uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [mul_comm, hx]
    rw [integral_eq_sum_cells hbt hint_tot, Finset.sum_congr rfl fun m _ ↦ hcell_eq m]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin (n + 1) ↦ m ≠ j.castSucc ∧ m ≠ j.succ)]
    have hpair : Finset.univ.filter (fun m : Fin (n + 1) ↦ ¬ (m ≠ j.castSucc ∧ m ≠ j.succ)) =
        {j.castSucc, j.succ} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, ne_eq,
        not_not, Finset.mem_insert, Finset.mem_singleton]
    rw [hpair, Finset.sum_pair Fin.castSucc_lt_succ.ne]
    have hkt1 : kt j.castSucc.castSucc = xm := by
      dsimp only [kt, xm]; rw [mkKnotVec_update, Function.update_of_ne
        (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := j.castSucc)))]
    have hkt2 : kt j.castSucc.succ = t := by
      dsimp only [kt]; rw [mkKnotVec_update, Function.update_self]
    have hkt3 : kt j.succ.castSucc = t := by rw [← Fin.succ_castSucc]; exact hkt2
    have hkt4 : kt j.succ.succ = xp := by
      dsimp only [kt, xp]; rw [mkKnotVec_update, Function.update_of_ne
        (Fin.ne_of_gt (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_succ (i := j))))]
    rw [hkt1, hkt2, hkt3, hkt4]; ring
  have hd_outer : HasDerivAt outer 0 (b j) := by
    rw [houter_const]; exact hasDerivAt_const (b j) (outer (b j))
  have ha_sub : IntervalIntegrable a volume xm xp :=
    ha_ii.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le hxm0 (le_trans (hxm.trans hxp).le hxp1))
      (Set.mem_uIcc_of_le (hxm0.trans (hxm.trans hxp).le) hxp1))
  have hd_left := (hasDerivAt_integral_right_of_continuousAt ha_sub ⟨hxm, hxp⟩ ha_cont).const_mul
    ((S j.castSucc) ^ 2)
  have hd_right := (hasDerivAt_integral_left_of_continuousAt ha_sub ⟨hxm, hxp⟩ ha_cont).const_mul
    ((S j.succ) ^ 2)
  refine (((hd_outer.add hd_left).add hd_right).congr_of_eventuallyEq hev).congr_deriv ?_
  have hS_step : S j.succ = S j.castSucc + c j.succ := by
    dsimp only [S]
    have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≤ j.succ) =
        insert j.succ (Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≤ j.castSucc)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert (by simp [Fin.not_le.mpr (Fin.castSucc_lt_succ (i := j))]),
      add_comm]
  have hsl : interiorLeftRightSlope c j = S j.castSucc + c j.succ / 2 := rfl
  rw [hS_step, hsl]; ring

/-- Partial derivative of `ritzParamObj a r₁ r₂ f α β c b` with respect to an interior
breakpoint `b j`, equal to `gradB a r₁ r₂ f α β c b j = c_{j+1} (q_j + β)`. -/
theorem hasDerivAt_ritzParamObj_coordB {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : MemLp a ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (j : Fin n)
    (ha_cont : ContinuousAt a (b j)) (hr₁_cont : ContinuousAt r₁ (b j))
    (hr₂_cont : ContinuousAt r₂ (b j)) (hf_cont : ContinuousAt f (b j)) :
    HasDerivAt (fun t ↦ ritzParamObj a r₁ r₂ f α β c (Function.update b j t))
      (gradB a r₁ r₂ f α β c b j) (b j) := by
  let xm := mkKnotVec b j.castSucc.castSucc; let xp := mkKnotVec b j.succ.succ
  have hxm : xm < b j := by
    have hlt := hb.strictMono (Fin.castSucc_lt_succ (i := j.castSucc))
    rwa [mkKnotVec_interior] at hlt
  have hxp : b j < xp := by
    have hlt := hb.strictMono (Fin.castSucc_lt_succ (i := j.succ))
    rwa [← Fin.succ_castSucc, mkKnotVec_interior] at hlt
  have hbj_Ioo : b j ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (hb.isIntervalSubdivision.apply_zero ▸
      hb.isIntervalSubdivision.monotone (Fin.zero_le _)) hxm,
     hxp.trans_le (hb.isIntervalSubdivision.apply_last ▸
      hb.isIntervalSubdivision.monotone (Fin.le_last _))⟩
  have ha_ii : IntegrableOn a (Set.Ioo (0 : ℝ) 1) volume := ha.integrable le_top
  have hd_dir :=
    (hasDerivAt_dirichletEnergy_breakpoint ha_ii α c hb j ha_cont).const_mul (1 / 2 : ℝ)
  let baseR : ℝ := α + ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
    c i * (1 - mkKnotVec b i.castSucc)
  have hright_ev : (fun t ↦ h1Right (paramReLU α c (Function.update b j t))) =ᶠ[𝓝 (b j)]
      fun t ↦ baseR + c j.succ * (1 - t) := by
    filter_upwards [Ioo_mem_nhds hxm hxp] with t ht
    rw [h1Right_def, paramReLU_def, h1Rep_shallowReLUH1]
    change FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t)) (mkCoeffVec α c) 1 = _
    rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) ↦ i ≠ j.succ)]
    have hfilt_not : Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i ≠ j.succ) = {j.succ} := by
      ext i; simp
    rw [hfilt_not, Finset.sum_singleton]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
        mkCoeffVec α c i.succ *
          FreeKnotSpline.relu (1 - mkKnotVec (Function.update b j t) i.castSucc) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
          c i * (1 - mkKnotVec b i.castSucc) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hne : i.castSucc ≠ j.castSucc.succ := fun h ↦
          (Finset.mem_filter.mp hi).2 (Fin.ext (by simpa using congrArg Fin.val h))
        rw [mkCoeffVec_succ, mkKnotVec_update, Function.update_of_ne hne,
          FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr (mkKnotVec_mem_Icc hb i.castSucc).2)]
    have h2 : mkCoeffVec α c j.succ.succ *
        FreeKnotSpline.relu (1 - mkKnotVec (Function.update b j t) j.succ.castSucc) =
        c j.succ * (1 - t) := by
      have hjt1 : t ≤ 1 := ht.2.le.trans (mkKnotVec_mem_Icc hb j.succ.succ).2
      rw [mkCoeffVec_succ, ← Fin.succ_castSucc, mkKnotVec_update, Function.update_self,
        FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hjt1)]
    rw [h1, h2]; ring
  have hd_bnd : HasDerivAt (fun t ↦ β * h1Right (paramReLU α c (Function.update b j t)))
      (β * (-c j.succ)) (b j) := by
    have hd_aff : HasDerivAt (fun t : ℝ ↦ baseR + c j.succ * (1 - t)) (c j.succ * (-1)) (b j) := by
      simpa using (((hasDerivAt_id (b j)).const_sub 1).const_mul (c j.succ)).const_add baseR
    exact ((hd_aff.congr_of_eventuallyEq hright_ev).const_mul β).congr_deriv (by ring)
  let uMinus (x : ℝ) : ℝ := α + ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
    c i * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc)
  let uPlus (x : ℝ) : ℝ := uMinus x + c j.succ * x
  let u0 : ℝ → ℝ := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)
  have hu0_eq_plus : ∀ x : ℝ, b j ≤ x → u0 x = uPlus x - c j.succ * b j := fun x hx ↦ by
    dsimp only [u0, uPlus, uMinus]; rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) ↦ i ≠ j.succ)]
    have hfn : Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i ≠ j.succ) = {j.succ} := by ext i; simp
    rw [hfn, Finset.sum_singleton, mkCoeffVec_succ, ← Fin.succ_castSucc, mkKnotVec_interior,
      FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx)]
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
        mkCoeffVec α c i.succ * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
          c i * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mkCoeffVec_succ]
    rw [hsum]; ring
  let gVal (y x : ℝ) : ℝ := (1 / 4 : ℝ) * r₁ x * y ^ 4 + (1 / 2 : ℝ) * r₂ x * y ^ 2 - f x * y
  have huMinus_cont : Continuous uMinus := by dsimp only [uMinus]; fun_prop
  have huPlus_cont : Continuous uPlus := huMinus_cont.add (continuous_const.mul continuous_id)
  have huMinus_mem : MemLp uMinus ⊤ μ₀ := continuous_memLp_top huMinus_cont
  have huPlus_mem : MemLp uPlus ⊤ μ₀ := continuous_memLp_top huPlus_cont
  have hg_ii : ∀ w : ℝ → ℝ, MemLp w ⊤ μ₀ →
      IntervalIntegrable (fun x ↦ gVal (w x) x) volume 0 1 := by
    intro w hw
    have i1 : IntervalIntegrable (fun x ↦ (1 / 4 : ℝ) * r₁ x * w x ^ 4) volume 0 1 := by
      simpa only [mul_assoc] using (ii_val_mul hr₁ (memLp_top_pow hw 4)).const_mul (1 / 4 : ℝ)
    have i2 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * r₂ x * w x ^ 2) volume 0 1 := by
      simpa only [mul_assoc] using (ii_val_mul hr₂ (memLp_top_pow hw 2)).const_mul (1 / 2 : ℝ)
    exact (i1.add i2).sub (by simpa only [mul_comm] using ii_top_mul hw hf)
  have hval_ev : (fun t ↦ ∫ x in (0 : ℝ)..1,
      ((1 / 4 : ℝ) * r₁ x * (TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) ^ 4 +
        (1 / 2 : ℝ) * r₂ x * (TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) ^ 2 -
        f x * TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x)) =ᶠ[𝓝 (b j)]
      fun t ↦ (∫ x in (0 : ℝ)..t, gVal (uMinus x) x) +
        ∫ x in t..1, gVal (uPlus x - c j.succ * t) x := by
    filter_upwards [Ioo_mem_nhds hxm hxp] with t ht
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (hb.isIntervalSubdivision.apply_zero ▸
        hb.isIntervalSubdivision.monotone (Fin.zero_le _)) ht.1,
       ht.2.trans_le (hb.isIntervalSubdivision.apply_last ▸
        hb.isIntervalSubdivision.monotone (Fin.le_last _))⟩
    let ut : ℝ → ℝ :=
      FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t)) (mkCoeffVec α c)
    have hut_ii : IntervalIntegrable (fun x ↦ gVal (ut x) x) volume 0 1 :=
      hg_ii ut (continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _))
    have hae01 : (fun x ↦ (1 / 4 : ℝ) * r₁ x *
          (TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) ^ 4 +
        (1 / 2 : ℝ) * r₂ x * (TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) ^ 2 -
        f x * TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) =ᵐ[μ₀]
        fun x ↦ gVal (ut x) x := by
      filter_upwards
        [value_ae_eq_shallowReLUH1 (mkKnotVec (Function.update b j t)) (mkCoeffVec α c)]
        with x hx
      rw [paramReLU_def, hx]
    rw [iInt_congr_ae hae01, ← intervalIntegral.integral_add_adjacent_intervals
      (hut_ii.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht01.1.le ht01.2.le)))
      (hut_ii.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht01.1.le ht01.2.le)))]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le ht01.1.le] at hx
      have hut_x : ut x = uMinus x := by
        dsimp only [ut, uMinus]; rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) ↦ i ≠ j.succ)]
        have hfn : Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i ≠ j.succ) = {j.succ} := by
          ext i; simp
        rw [hfn, Finset.sum_singleton, mkCoeffVec_succ, ← Fin.succ_castSucc, mkKnotVec_update,
          Function.update_self, FreeKnotSpline.relu_of_nonpos (sub_nonpos.mpr hx.2), mul_zero,
          add_zero]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
          have hne : i.castSucc ≠ j.castSucc.succ := fun h ↦
            (Finset.mem_filter.mp hi).2 (Fin.ext (by simpa using congrArg Fin.val h))
          rw [mkCoeffVec_succ, Function.update_of_ne hne]
      rw [hut_x]
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le ht01.2.le] at hx
      have hut_x : ut x = uPlus x - c j.succ * t := by
        dsimp only [ut, uPlus, uMinus]
        rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) ↦ i ≠ j.succ)]
        have hfn : Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i ≠ j.succ) = {j.succ} := by
          ext i; simp
        rw [hfn, Finset.sum_singleton, mkCoeffVec_succ, ← Fin.succ_castSucc, mkKnotVec_update,
          Function.update_self, FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr hx.1)]
        have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
            mkCoeffVec α c i.succ *
              FreeKnotSpline.relu (x - Function.update (mkKnotVec b) j.castSucc.succ t i.castSucc) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
              c i * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i.castSucc ≠ j.castSucc.succ := fun h ↦
              (Finset.mem_filter.mp hi).2 (Fin.ext (by simpa using congrArg Fin.val h))
            rw [mkCoeffVec_succ, Function.update_of_ne hne]
        rw [hsum]; ring
      rw [hut_x]
  have hd_left_val : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..t, gVal (uMinus x) x)
      (gVal (uMinus (b j)) (b j)) (b j) :=
    hasDerivAt_integral_right_of_continuousAt (hg_ii uMinus huMinus_mem) hbj_Ioo
      (by dsimp only [gVal]; fun_prop)
  let h0 (x : ℝ) : ℝ := gVal (uPlus x) x
  let h1 (x : ℝ) : ℝ := -c j.succ * (r₁ x * (uPlus x) ^ 3 + r₂ x * uPlus x - f x)
  let h2 (x : ℝ) : ℝ := (c j.succ) ^ 2 * ((3 / 2 : ℝ) * r₁ x * (uPlus x) ^ 2 + (1 / 2 : ℝ) * r₂ x)
  let h3 (x : ℝ) : ℝ := -(c j.succ) ^ 3 * (r₁ x * uPlus x)
  let h4 (x : ℝ) : ℝ := (1 / 4 : ℝ) * (c j.succ) ^ 4 * r₁ x
  have hf_ii : IntervalIntegrable f volume 0 1 := ii_Ioo hf
  have ih0 : IntervalIntegrable h0 volume 0 1 := hg_ii uPlus huPlus_mem
  have ih1 : IntervalIntegrable h1 volume 0 1 :=
    (((ii_val_mul hr₁ (memLp_top_pow huPlus_mem 3)).add
      (ii_val_mul hr₂ huPlus_mem)).sub hf_ii).const_mul _
  have ih2a : IntervalIntegrable (fun x ↦ (3 / 2 : ℝ) * r₁ x * (uPlus x) ^ 2) volume 0 1 := by
    simpa only [mul_assoc] using (ii_val_mul hr₁ (memLp_top_pow huPlus_mem 2)).const_mul (3 / 2 : ℝ)
  have ih2b : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * r₂ x) volume 0 1 :=
    (ii_Ioo (hr₂.integrable le_top)).const_mul (1 / 2 : ℝ)
  have ih2 : IntervalIntegrable h2 volume 0 1 := (ih2a.add ih2b).const_mul _
  have ih3 : IntervalIntegrable h3 volume 0 1 := (ii_val_mul hr₁ huPlus_mem).const_mul _
  have ih4 : IntervalIntegrable h4 volume 0 1 :=
    (ii_Ioo (hr₁.integrable le_top)).const_mul ((1 / 4 : ℝ) * (c j.succ) ^ 4)
  have ch0 : ContinuousAt h0 (b j) := by dsimp only [h0, gVal]; fun_prop
  have ch1 : ContinuousAt h1 (b j) := by dsimp only [h1]; fun_prop
  have ch2 : ContinuousAt h2 (b j) := by dsimp only [h2]; fun_prop
  have ch3 : ContinuousAt h3 (b j) := by dsimp only [h3]; fun_prop
  have ch4 : ContinuousAt h4 (b j) := by dsimp only [h4]; fun_prop
  have hd_term : ∀ (m : ℕ) (hm : ℝ → ℝ), IntervalIntegrable hm volume 0 1 →
      ContinuousAt hm (b j) →
      HasDerivAt (fun t ↦ t ^ m * ∫ x in t..1, hm x)
        (((m : ℝ) * (b j) ^ (m - 1)) * (∫ x in (b j)..1, hm x) + (b j) ^ m * (-hm (b j))) (b j) :=
    fun m hm ihm chm ↦
      (((hasDerivAt_id (b j)).pow m).mul
        (hasDerivAt_integral_left_of_continuousAt ihm hbj_Ioo chm)).congr_deriv (by simp)
  have hpoly_ev : (fun t ↦ ∫ x in t..1, gVal (uPlus x - c j.succ * t) x) =ᶠ[𝓝 (b j)]
      fun t ↦ (t ^ 0 * ∫ x in t..1, h0 x) + (t ^ 1 * ∫ x in t..1, h1 x) +
        (t ^ 2 * ∫ x in t..1, h2 x) + (t ^ 3 * ∫ x in t..1, h3 x) +
        (t ^ 4 * ∫ x in t..1, h4 x) := by
    filter_upwards [Ioo_mem_nhds hbj_Ioo.1 hbj_Ioo.2] with t ht
    have sub_ii : ∀ (hm : ℝ → ℝ), IntervalIntegrable hm volume 0 1 →
        IntervalIntegrable hm volume t 1 := fun hm ihm ↦
      ihm.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht.1.le ht.2.le))
    rw [← intervalIntegral.integral_const_mul (t ^ 0),
      ← intervalIntegral.integral_const_mul (t ^ 1),
      ← intervalIntegral.integral_const_mul (t ^ 2), ← intervalIntegral.integral_const_mul (t ^ 3),
      ← intervalIntegral.integral_const_mul (t ^ 4),
      ← intervalIntegral.integral_add ((sub_ii h0 ih0).const_mul _) ((sub_ii h1 ih1).const_mul _),
      ← intervalIntegral.integral_add
        (((sub_ii h0 ih0).const_mul _).add ((sub_ii h1 ih1).const_mul _))
        ((sub_ii h2 ih2).const_mul _),
      ← intervalIntegral.integral_add ((((sub_ii h0 ih0).const_mul _).add
        ((sub_ii h1 ih1).const_mul _)).add ((sub_ii h2 ih2).const_mul _))
        ((sub_ii h3 ih3).const_mul _),
      ← intervalIntegral.integral_add (((((sub_ii h0 ih0).const_mul _).add
        ((sub_ii h1 ih1).const_mul _)).add ((sub_ii h2 ih2).const_mul _)).add
        ((sub_ii h3 ih3).const_mul _)) ((sub_ii h4 ih4).const_mul _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [gVal, h0, h1, h2, h3, h4]; ring
  have hd_right_val : HasDerivAt (fun t ↦ ∫ x in t..1, gVal (uPlus x - c j.succ * t) x)
      (-gVal (uMinus (b j)) (b j) +
        c j.succ * ∫ x in (b j)..1, (f x - reactionHat r₁ r₂ u0 x)) (b j) := by
    have hd_sum := ((((hd_term 0 h0 ih0 ch0).add (hd_term 1 h1 ih1 ch1)).add
      (hd_term 2 h2 ih2 ch2)).add (hd_term 3 h3 ih3 ch3)).add (hd_term 4 h4 ih4 ch4)
    refine (hd_sum.congr_of_eventuallyEq hpoly_ev).congr_deriv ?_
    have hi_sub : IntervalIntegrable (fun x ↦ f x - reactionHat r₁ r₂ u0 x) volume (b j) 1 := by
      have i0 : IntervalIntegrable (fun x ↦ f x - reactionHat r₁ r₂ u0 x) volume 0 1 :=
        hf_ii.sub ((ii_val_mul hr₁ (memLp_top_pow
          (continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)) 3)).add
          (ii_val_mul hr₂ (continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _))))
      exact i0.mono_set
        (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj_Ioo.1.le hbj_Ioo.2.le))
    have hi1 :=
      ih1.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj_Ioo.1.le hbj_Ioo.2.le))
    have hi2 :=
      ih2.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj_Ioo.1.le hbj_Ioo.2.le))
    have hi3 :=
      ih3.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj_Ioo.1.le hbj_Ioo.2.le))
    have hi4 :=
      ih4.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj_Ioo.1.le hbj_Ioo.2.le))
    have h_int_comb :
        (2 : ℝ) * (b j) ^ 1 * (∫ x in (b j)..1, h2 x) +
        (3 : ℝ) * (b j) ^ 2 * (∫ x in (b j)..1, h3 x) +
        (4 : ℝ) * (b j) ^ 3 * (∫ x in (b j)..1, h4 x) +
        (1 : ℝ) * (b j) ^ 0 * (∫ x in (b j)..1, h1 x) =
        c j.succ * ∫ x in (b j)..1, (f x - reactionHat r₁ r₂ u0 x) := by
      rw [← intervalIntegral.integral_const_mul ((2 : ℝ) * (b j) ^ 1),
        ← intervalIntegral.integral_const_mul ((3 : ℝ) * (b j) ^ 2),
        ← intervalIntegral.integral_const_mul ((4 : ℝ) * (b j) ^ 3),
        ← intervalIntegral.integral_const_mul ((1 : ℝ) * (b j) ^ 0),
        ← intervalIntegral.integral_add (hi2.const_mul _) (hi3.const_mul _),
        ← intervalIntegral.integral_add ((hi2.const_mul _).add (hi3.const_mul _)) (hi4.const_mul _),
        ← intervalIntegral.integral_add (((hi2.const_mul _).add (hi3.const_mul _)).add
          (hi4.const_mul _)) (hi1.const_mul _), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hbj_Ioo.2.le] at hx
      rw [reactionHat_def]
      rw [hu0_eq_plus x hx.1]; dsimp only [h1, h2, h3, h4]; ring
    have h_bnd_comb :
        (b j) ^ 0 * -h0 (b j) + (b j) ^ 1 * -h1 (b j) + (b j) ^ 2 * -h2 (b j) +
        (b j) ^ 3 * -h3 (b j) + (b j) ^ 4 * -h4 (b j) = -gVal (uMinus (b j)) (b j) := by
      have hplus_bj : uPlus (b j) - c j.succ * b j = uMinus (b j) := by dsimp only [uPlus]; ring
      calc (b j) ^ 0 * -h0 (b j) + (b j) ^ 1 * -h1 (b j) + (b j) ^ 2 * -h2 (b j) +
            (b j) ^ 3 * -h3 (b j) + (b j) ^ 4 * -h4 (b j)
          = -gVal (uPlus (b j) - c j.succ * b j) (b j) := by
              dsimp only [gVal, h0, h1, h2, h3, h4]; ring
        _ = -gVal (uMinus (b j)) (b j) := by rw [hplus_bj]
    norm_num at h_int_comb h_bnd_comb ⊢
    linarith
  have hd_val : HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1,
      ((1 / 4 : ℝ) * r₁ x * (TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) ^ 4 +
        (1 / 2 : ℝ) * r₂ x * (TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) ^ 2 -
        f x * TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x))
      (c j.succ * ∫ x in (b j)..1, (f x - reactionHat r₁ r₂ u0 x)) (b j) := by
    refine ((hd_left_val.add hd_right_val).congr_of_eventuallyEq hval_ev).congr_deriv ?_
    ring
  have hobj_eq : ∀ t : ℝ, ritzParamObj a r₁ r₂ f α β c (Function.update b j t) =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1,
        a x * (TauCeti.W1p.gradient (paramReLU α c (Function.update b j t)) x) ^ 2) +
      (∫ x in (0 : ℝ)..1,
        ((1 / 4 : ℝ) * r₁ x * (TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) ^ 4 +
          (1 / 2 : ℝ) * r₂ x * (TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) ^ 2 -
          f x * TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x)) -
      β * h1Right (paramReLU α c (Function.update b j t)) := fun t ↦ by
    let z := paramReLU α c (Function.update b j t)
    have i1 := ii_grad_sq ha z
    have i2a : IntervalIntegrable (fun x ↦ (1 / 4 : ℝ) * r₁ x * (TauCeti.W1p.value z x) ^ 4)
        volume 0 1 := by
      simpa only [mul_assoc] using (ii_val_mul hr₁ (memLp_top_pow (memLp_value_top z) 4)).const_mul
        (1 / 4 : ℝ)
    have i2b : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * r₂ x * (TauCeti.W1p.value z x) ^ 2)
        volume 0 1 := by
      simpa only [mul_assoc] using (ii_val_mul hr₂ (memLp_top_pow (memLp_value_top z) 2)).const_mul
        (1 / 2 : ℝ)
    have i2 : IntervalIntegrable (fun x ↦ (1 / 4 : ℝ) * r₁ x * (TauCeti.W1p.value z x) ^ 4 +
        (1 / 2 : ℝ) * r₂ x * (TauCeti.W1p.value z x) ^ 2 - f x * TauCeti.W1p.value z x)
        volume 0 1 :=
      (i2a.add i2b).sub (by simpa only [mul_comm] using ii_top_mul (memLp_value_top z) hf)
    rw [ritzParamObj_def, ritzFunctional_def, ritzLinearForm_def,
      ← intervalIntegral.integral_const_mul (1 / 2 : ℝ)
        (fun x ↦ a x * (TauCeti.W1p.gradient z x) ^ 2),
      ← intervalIntegral.integral_add (i1.const_mul (1 / 2 : ℝ)) i2]
    have hint_id : ∫ x in (0 : ℝ)..1,
        ((1 / 2 : ℝ) * (a x * (TauCeti.W1p.gradient z x) ^ 2) +
          ((1 / 4 : ℝ) * r₁ x * (TauCeti.W1p.value z x) ^ 4 +
            (1 / 2 : ℝ) * r₂ x * (TauCeti.W1p.value z x) ^ 2 - f x * TauCeti.W1p.value z x)) =
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (a x * (TauCeti.W1p.gradient z x) ^ 2 +
          (1 / 2 : ℝ) * r₁ x * (TauCeti.W1p.value z x) ^ 4 +
          r₂ x * (TauCeti.W1p.value z x) ^ 2)) -
        ∫ x in (0 : ℝ)..1, f x * TauCeti.W1p.value z x := by
      rw [← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
        ← intervalIntegral.integral_sub ((ii_ritzEnergy ha hr₁ hr₂ z).const_mul (1 / 2 : ℝ))
          (by simpa only [mul_comm] using ii_top_mul (memLp_value_top z) hf)]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    dsimp only [z] at hint_id
    linarith
  have hfun_eq : (fun t ↦ ritzParamObj a r₁ r₂ f α β c (Function.update b j t)) =
      fun t ↦ (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1,
        a x * (TauCeti.W1p.gradient (paramReLU α c (Function.update b j t)) x) ^ 2) +
      (∫ x in (0 : ℝ)..1,
        ((1 / 4 : ℝ) * r₁ x * (TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) ^ 4 +
          (1 / 2 : ℝ) * r₂ x * (TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x) ^ 2 -
          f x * TauCeti.W1p.value (paramReLU α c (Function.update b j t)) x)) -
      β * h1Right (paramReLU α c (Function.update b j t)) := funext hobj_eq
  rw [hfun_eq]
  refine ((hd_dir.add hd_val).sub hd_bnd).congr_deriv ?_
  rw [gradB_apply, breakpointResidual_apply]; dsimp only [u0]; ring

private lemma isStrictIntervalSubdivision_mkKnotVec_iff {n : ℕ} (b : Fin n → ℝ) :
    Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 ↔
      (∀ i : Fin n, 0 < b i ∧ b i < 1) ∧ StrictMono b := by
  rw [Order.isStrictIntervalSubdivision_iff]
  constructor
  · rintro ⟨hmono, _, _⟩
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · have h := hmono (Fin.succ_pos i.castSucc)
      rwa [mkKnotVec_zero, mkKnotVec_interior] at h
    · have h := hmono (Fin.castSucc_lt_last i.succ)
      rwa [← Fin.succ_castSucc, mkKnotVec_last, mkKnotVec_interior] at h
    · have h := hmono (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij))
      rwa [mkKnotVec_interior, mkKnotVec_interior] at h
  · rintro ⟨hb01, hmono⟩
    refine ⟨fun p q hpq ↦ ?_, mkKnotVec_zero b, mkKnotVec_last b⟩
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ p
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ q
      · exact absurd hpq (lt_irrefl _)
      · obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
        · rw [mkKnotVec_zero, mkKnotVec_interior]; exact (hb01 m).1
        · rw [mkKnotVec_zero, Fin.succ_last, mkKnotVec_last]; exact zero_lt_one
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ q
      · exact absurd hpq (Fin.not_lt_zero _)
      · obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
        · obtain ⟨k, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
          · rw [mkKnotVec_interior, mkKnotVec_interior]
            apply hmono; rw [Fin.lt_def, Fin.val_succ, Fin.val_succ, Fin.val_castSucc,
              Fin.val_castSucc] at hpq; omega
          · rw [Fin.lt_def, Fin.val_succ, Fin.val_succ, Fin.val_last, Fin.val_castSucc] at hpq
            omega
        · obtain ⟨k, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
          · rw [Fin.succ_last, mkKnotVec_last, mkKnotVec_interior]; exact (hb01 k).2
          · exact absurd hpq (lt_irrefl _)

/-- The set of interior breakpoint vectors `b : Fin n → ℝ` forming a strict subdivision of `[0, 1]`
is open in `Fin n → ℝ`. -/
lemma isOpen_strictInteriorKnots (n : ℕ) :
    IsOpen {b : Fin n → ℝ | Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1} := by
  have heq : {b : Fin n → ℝ | Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1} =
      (⋂ i : Fin n, {b : Fin n → ℝ | 0 < b i} ∩ {b : Fin n → ℝ | b i < 1}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {b : Fin n → ℝ | b i < b j}) := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      isStrictIntervalSubdivision_mkKnotVec_iff]; rfl
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ IsOpen.inter
    (isOpen_lt continuous_const (continuous_apply i))
    (isOpen_lt (continuous_apply i) continuous_const)) ?_
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply i) (continuous_apply j)

private lemma continuousAt_gradB {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1))
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1))
    (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (j : Fin n) :
    ContinuousAt (fun b' ↦ gradB a r₁ r₂ f α β c b' j) b := by
  have hbj_Ioo : b j ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by simpa using hb.strictMono (Fin.succ_pos j.castSucc),
     by simpa using hb.strictMono (Fin.castSucc_lt_last j.succ)⟩
  have ha_cont : ContinuousAt (fun b' : Fin n → ℝ ↦ a (b' j)) b :=
    ContinuousAt.comp (g := a) (f := fun p : Fin n → ℝ ↦ p j)
      (ha.continuousAt (Icc_mem_nhds hbj_Ioo.1 hbj_Ioo.2)) (continuous_apply j).continuousAt
  let G (b' : Fin n → ℝ) (x : ℝ) : ℝ :=
    f x - reactionHat r₁ r₂ (FreeKnotSpline.reluExpansion (mkKnotVec b') (mkCoeffVec α c)) x
  have hG_cont_x : ∀ b' : Fin n → ℝ, ContinuousOn (G b') (Set.Icc (0 : ℝ) 1) := fun b' ↦ by
    dsimp only [G]; simp_rw [reactionHat_def]
    have hexp : ContinuousOn
        (FreeKnotSpline.reluExpansion (mkKnotVec b') (mkCoeffVec α c)) (Set.Icc (0 : ℝ) 1) :=
      (FreeKnotSpline.continuous_reluExpansion _ _).continuousOn
    exact hf.sub ((hr₁.mul (hexp.pow 3)).add (hr₂.mul hexp))
  have hint_cont : ContinuousAt (fun b' : Fin n → ℝ ↦ ∫ x in (b' j)..1, G b' x) b := by
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.bddAbove_image hf.norm
    obtain ⟨Mr₁, hMr₁⟩ := isCompact_Icc.bddAbove_image hr₁.norm
    obtain ⟨Mr₂, hMr₂⟩ := isCompact_Icc.bddAbove_image hr₂.norm
    let U := {b' : Fin n → ℝ | Order.IsStrictIntervalSubdivision (mkKnotVec b') 0 1}
    let B₀ : ℝ := |α| + ∑ i : Fin (n + 1), |c i|
    have hu_bd : ∀ b' ∈ U, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |FreeKnotSpline.reluExpansion (mkKnotVec b') (mkCoeffVec α c) x| ≤ B₀ :=
      fun b' hb' x hx ↦ by
      rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero]
      simp_rw [mkCoeffVec_succ]
      calc |α + ∑ i : Fin (n + 1), c i * FreeKnotSpline.relu (x - mkKnotVec b' i.castSucc)|
          ≤ |α| + ∑ i : Fin (n + 1), |c i * FreeKnotSpline.relu (x - mkKnotVec b' i.castSucc)| :=
            (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) |α|)
        _ ≤ |α| + ∑ i : Fin (n + 1), |c i| := by
            refine add_le_add_right (Finset.sum_le_sum fun (i : Fin (n + 1)) _ ↦ ?_) |α|
            rw [abs_mul, abs_of_nonneg (FreeKnotSpline.relu_nonneg _)]
            exact (mul_le_mul_of_nonneg_left (reluBasisFull_le_one hb' i hx)
              (abs_nonneg (c i))).trans_eq (mul_one _)
    let M : ℝ := max Mf 0 + max Mr₁ 0 * B₀ ^ 3 + max Mr₂ 0 * B₀
    have hM_pos : 0 < M + 1 := by dsimp only [M]; positivity
    have hG_bd : ∀ b' ∈ U, ∀ x ∈ Set.Icc (0 : ℝ) 1, |G b' x| ≤ M := fun b' hb' x hx ↦ by
      have hf_x : |f x| ≤ max Mf 0 := (hMf ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      have hr1_x : |r₁ x| ≤ max Mr₁ 0 := (hMr₁ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      have hr2_x : |r₂ x| ≤ max Mr₂ 0 := (hMr₂ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      have hu_x := hu_bd b' hb' x hx
      have hB0 : 0 ≤ B₀ := by dsimp only [B₀]; positivity
      have hMr1_nn : 0 ≤ max Mr₁ 0 := le_max_right _ _
      have hMr2_nn : 0 ≤ max Mr₂ 0 := le_max_right _ _
      dsimp only [G]; rw [reactionHat_def]
      let uval := FreeKnotSpline.reluExpansion (mkKnotVec b') (mkCoeffVec α c) x
      have habs3 : |r₁ x * uval ^ 3 + r₂ x * uval| ≤ |r₁ x| * |uval| ^ 3 + |r₂ x| * |uval| :=
        (abs_add_le _ _).trans (by simp only [abs_mul, abs_pow, le_refl])
      calc |f x - (r₁ x * uval ^ 3 + r₂ x * uval)|
          ≤ |f x| + |r₁ x * uval ^ 3 + r₂ x * uval| := abs_sub _ _
        _ ≤ max Mf 0 + (max Mr₁ 0 * B₀ ^ 3 + max Mr₂ 0 * B₀) :=
            add_le_add hf_x (habs3.trans (add_le_add
              (mul_le_mul hr1_x (pow_le_pow_left₀ (abs_nonneg _) hu_x 3) (by positivity) hMr1_nn)
              (mul_le_mul hr2_x hu_x (abs_nonneg _) hMr2_nn)))
        _ = M := by dsimp only [M]; ring
    let L : ℝ := (max Mr₁ 0 * (3 * B₀ ^ 2) + max Mr₂ 0) * ∑ i : Fin (n + 1), |c i|
    have hG_lip : ∀ b' ∈ U, ∀ x ∈ Set.Icc (0 : ℝ) 1, |G b' x - G b x| ≤ L * ‖b' - b‖ :=
      fun b' hb' x hx ↦ by
        let u' := FreeKnotSpline.reluExpansion (mkKnotVec b') (mkCoeffVec α c) x
        let u := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x
        have hu'_le : |u'| ≤ B₀ := hu_bd b' hb' x hx
        have hu_le : |u| ≤ B₀ := hu_bd b hb x hx
        have hu_diff : |u' - u| ≤ (∑ i : Fin (n + 1), |c i|) * ‖b' - b‖ := by
          dsimp only [u', u]
          rw [FreeKnotSpline.reluExpansion_eq_add_sum, FreeKnotSpline.reluExpansion_eq_add_sum,
            mkCoeffVec_zero, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [mkCoeffVec_succ, ← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hrel : |FreeKnotSpline.relu (x - mkKnotVec b' i.castSucc) -
              FreeKnotSpline.relu (x - mkKnotVec b i.castSucc)| ≤
              |mkKnotVec b' i.castSucc - mkKnotVec b i.castSucc| := by
            rw [FreeKnotSpline.relu_def, FreeKnotSpline.relu_def, max_comm 0, max_comm 0]
            calc |max (x - mkKnotVec b' i.castSucc) 0 - max (x - mkKnotVec b i.castSucc) 0|
                ≤ |(x - mkKnotVec b' i.castSucc) - (x - mkKnotVec b i.castSucc)| :=
                  abs_max_sub_max_le_abs _ _ 0
              _ = |mkKnotVec b' i.castSucc - mkKnotVec b i.castSucc| := by
                  rw [show (x - mkKnotVec b' i.castSucc) - (x - mkKnotVec b i.castSucc) =
                    -(mkKnotVec b' i.castSucc - mkKnotVec b i.castSucc) by ring, abs_neg]
          refine hrel.trans ?_
          generalize hk : i.castSucc = k
          refine Fin.cases (by simp [mkKnotVec_zero]) (fun m ↦ ?_) k
          refine Fin.lastCases ?_ (fun r ↦ ?_) m
          · rw [Fin.succ_last, mkKnotVec_last, mkKnotVec_last, sub_self, abs_zero]
            exact norm_nonneg _
          · rw [mkKnotVec_interior, mkKnotVec_interior, ← Real.norm_eq_abs]
            simpa using norm_le_pi_norm (b' - b) r
        have hcube : |u' ^ 3 - u ^ 3| ≤ 3 * B₀ ^ 2 * |u' - u| := by
          rw [show u' ^ 3 - u ^ 3 = (u' - u) * (u' ^ 2 + u' * u + u ^ 2) by ring, abs_mul,
            mul_comm (3 * B₀ ^ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |u' ^ 2 + u' * u + u ^ 2| ≤ |u'| ^ 2 + |u'| * |u| + |u| ^ 2 := by
                have h1 := abs_add_le (u' ^ 2 + u' * u) (u ^ 2)
                have h2 := abs_add_le (u' ^ 2) (u' * u)
                simp only [abs_pow, abs_mul] at h1 h2
                linarith
            _ ≤ B₀ ^ 2 + B₀ * B₀ + B₀ ^ 2 := by gcongr
            _ = 3 * B₀ ^ 2 := by ring
        have hr1_x : |r₁ x| ≤ max Mr₁ 0 := (hMr₁ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
        have hr2_x : |r₂ x| ≤ max Mr₂ 0 := (hMr₂ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
        have hG_eq : G b' x - G b x = -(r₁ x * (u' ^ 3 - u ^ 3) + r₂ x * (u' - u)) := by
          dsimp only [G, u', u]; rw [reactionHat_def, reactionHat_def]; ring
        rw [hG_eq, abs_neg]
        calc |r₁ x * (u' ^ 3 - u ^ 3) + r₂ x * (u' - u)|
            ≤ |r₁ x| * |u' ^ 3 - u ^ 3| + |r₂ x| * |u' - u| :=
              (abs_add_le _ _).trans (by simp [abs_mul])
          _ ≤ max Mr₁ 0 * (3 * B₀ ^ 2 * |u' - u|) + max Mr₂ 0 * |u' - u| := by gcongr
          _ = (max Mr₁ 0 * (3 * B₀ ^ 2) + max Mr₂ 0) * |u' - u| := by ring
          _ ≤ L * ‖b' - b‖ := by
              dsimp only [L]
              nlinarith [show 0 ≤ max Mr₁ 0 * (3 * B₀ ^ 2) + max Mr₂ 0 by positivity]
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hU_nhds : U ∈ 𝓝 b := (isOpen_strictInteriorKnots n).mem_nhds hb
    obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hL_pos : 0 < L + 1 := by dsimp only [L]; positivity
    let δ := min δ₁ (min (ε / (2 * (M + 1))) (ε / (2 * (L + 1))))
    refine ⟨δ, lt_min hδ₁ (lt_min (div_pos hε (by positivity)) (div_pos hε (by positivity))),
      fun b' hb' ↦ ?_⟩
    have hb'_dist : ‖b' - b‖ < δ := by simpa [dist_eq_norm] using hb'
    have hb'_U : b' ∈ U := hballU (by
      rw [Metric.mem_ball, dist_eq_norm]; exact hb'_dist.trans_le (min_le_left _ _))
    have hb'j_Icc : b' j ∈ Set.Icc (0 : ℝ) 1 := by
      have h0 := mkKnotVec_mem_Icc hb'_U j.castSucc.succ
      rwa [mkKnotVec_interior] at h0
    have hbj_Icc : b j ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hbj_Ioo
    have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (ContinuousOn.intervalIntegrable
        ((hG_cont_x b').mono (Set.uIcc_subset_Icc hb'j_Icc hbj_Icc)) (μ := volume))
      (ContinuousOn.intervalIntegrable
        ((hG_cont_x b').mono (Set.uIcc_subset_Icc hbj_Icc h1_Icc)) (μ := volume))
    have hsub_int := intervalIntegral.integral_sub
      (ContinuousOn.intervalIntegrable
        ((hG_cont_x b').mono (Set.uIcc_subset_Icc hbj_Icc h1_Icc)) (μ := volume))
      (ContinuousOn.intervalIntegrable
        ((hG_cont_x b).mono (Set.uIcc_subset_Icc hbj_Icc h1_Icc)) (μ := volume))
    rw [Real.dist_eq, ← hadj, add_sub_assoc, ← hsub_int]
    have ht1 : |∫ x in (b' j)..(b j), G b' x| ≤ M * |b' j - b j| := by
      simpa only [Real.norm_eq_abs, abs_sub_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (f := G b') fun x hx ↦
          Real.norm_eq_abs _ ▸
            hG_bd b' hb'_U x (Set.uIcc_subset_Icc hb'j_Icc hbj_Icc (Set.uIoc_subset_uIcc hx))
    have ht2 : |∫ x in (b j)..1, (G b' x - G b x)| ≤ (L * ‖b' - b‖) * |1 - b j| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const
          (C := L * ‖b' - b‖) (f := fun x ↦ G b' x - G b x) fun x hx ↦
          Real.norm_eq_abs _ ▸
            hG_lip b' hb'_U x (Set.uIcc_subset_Icc hbj_Icc h1_Icc (Set.uIoc_subset_uIcc hx))
    have hbj_norm : |b' j - b j| ≤ ‖b' - b‖ := by
      rw [← Real.norm_eq_abs]; simpa using norm_le_pi_norm (b' - b) j
    have h1bj : |1 - b j| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hbj_Icc.2)]; linarith [hbj_Icc.1]
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
    have hb_part1 : M * |b' j - b j| < ε / 2 := by
      have h1 : ‖b' - b‖ < ε / (2 * (M + 1)) :=
        hb'_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hne : M + 1 ≠ 0 := by positivity
      calc M * |b' j - b j| ≤ (M + 1) * ‖b' - b‖ := by nlinarith [abs_nonneg (b' j - b j)]
        _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left h1 hM_pos
        _ = ε / 2 := by field_simp [hne]
    have hb_part2 : (L * ‖b' - b‖) * |1 - b j| < ε / 2 := by
      have h2 : ‖b' - b‖ < ε / (2 * (L + 1)) :=
        hb'_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hne : L + 1 ≠ 0 := by positivity
      calc (L * ‖b' - b‖) * |1 - b j| ≤ (L * ‖b' - b‖) * 1 :=
            mul_le_mul_of_nonneg_left h1bj (mul_nonneg hL_nn (norm_nonneg _))
        _ ≤ (L + 1) * ‖b' - b‖ := by nlinarith [norm_nonneg (b' - b)]
        _ < (L + 1) * (ε / (2 * (L + 1))) := mul_lt_mul_of_pos_left h2 hL_pos
        _ = ε / 2 := by field_simp [hne]
    linarith [abs_add_le (∫ x in (b' j)..(b j), G b' x) (∫ x in (b j)..1, (G b' x - G b x))]
  simp only [gradB_apply, breakpointResidual_apply]
  exact continuousAt_const.mul
    ((hint_cont.sub (ha_cont.mul continuousAt_const)).add continuousAt_const)

/-- Fréchet derivative of `b ↦ ritzParamObj a r₁ r₂ f α β c b` with respect to the interior
breakpoints `b : Fin n → ℝ`, given by `gradB a r₁ r₂ f α β c b`. -/
theorem hasFDerivAt_ritzParamObj_b {n : ℕ} {a r₁ r₂ f : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (0 : ℝ) 1))
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1))
    (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) :
    HasFDerivAt (fun b' ↦ ritzParamObj a r₁ r₂ f α β c b')
      (∑ j : Fin n, gradB a r₁ r₂ f α β c b j •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)) b := by
  let U := {b' : Fin n → ℝ | Order.IsStrictIntervalSubdivision (mkKnotVec b') 0 1}
  have hcontOn_memLp : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (0 : ℝ) 1) → MemLp g ⊤ μ₀ := by
    intro g hg
    obtain ⟨Cg, hCg⟩ := isCompact_Icc.bddAbove_image hg.norm
    exact MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)) Cg <|
      (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
        hCg ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩
  have ha_mem := hcontOn_memLp a ha
  have hr₁_mem := hcontOn_memLp r₁ hr₁
  have hr₂_mem := hcontOn_memLp r₂ hr₂
  have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume :=
    (hcontOn_memLp f hf).integrable le_top
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hballU⟩ := Metric.mem_nhds_iff.mp ((isOpen_strictInteriorKnots n).mem_nhds hb)
  have hgrad_cont : ∀ j : Fin n, ∀ᶠ y in 𝓝 b,
      |gradB a r₁ r₂ f α β c y j - gradB a r₁ r₂ f α β c b j| ≤ ε / (n + 1 : ℝ) := fun j ↦
    ((continuousAt_gradB ha hr₁ hr₂ hf α β c hb j).eventually
      (Metric.closedBall_mem_nhds (gradB a r₁ r₂ f α β c b j)
        (div_pos hε (by positivity : (0 : ℝ) < n + 1)))).mono fun y hy ↦ by
        rwa [Real.dist_eq] at hy
  obtain ⟨δ₁, hδ₁, hballG⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_all.mpr hgrad_cont)
  filter_upwards [Metric.ball_mem_nhds b (lt_min hδ₀ hδ₁)] with b' hb'
  have hdist : ‖b' - b‖ < min δ₀ δ₁ := by simpa [dist_eq_norm] using hb'
  let h : Fin n → ℝ := b' - b
  let step (k : ℕ) : Fin n → ℝ := fun i ↦ if i.val < k then b' i else b i
  have hstep_zero : step 0 = b := by ext i; simp [step]
  have hstep_n : step n = b' := by ext i; simp [step, i.isLt]
  have hstep_ball : ∀ (j : Fin n) (t : ℝ), t ∈ Set.uIcc (b j) (b' j) →
      ‖Function.update (step j.val) j t - b‖ ≤ ‖h‖ := fun j t ht ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg h)]
    intro i; simp only [Pi.sub_apply]
    by_cases hij : i = j
    · subst hij; rw [Function.update_self, Real.norm_eq_abs]
      exact (Set.abs_sub_left_of_mem_uIcc ht).trans (by
        simpa [h, Real.norm_eq_abs] using norm_le_pi_norm h i)
    · rw [Function.update_of_ne hij]; dsimp only [step]
      split_ifs with hlt
      · simpa [h] using norm_le_pi_norm h i
      · simp [norm_nonneg]
  have hstep_upd : ∀ j : Fin n, step (j.val + 1) = Function.update (step j.val) j (b' j) :=
    fun j ↦ by
      ext i; dsimp only [step]
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij]
        have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
        simp [hiff]
  have hstep_at : ∀ j : Fin n, step j.val j = b j := fun j ↦ by simp [step]
  have hcoord_bound : ∀ j : Fin n,
      |ritzParamObj a r₁ r₂ f α β c (step (j.val + 1)) -
        ritzParamObj a r₁ r₂ f α β c (step j.val) -
        gradB a r₁ r₂ f α β c b j * (b' j - b j)| ≤ (ε / (n + 1 : ℝ)) * ‖h‖ := fun j ↦ by
    let φ : ℝ → ℝ := fun t ↦
      ritzParamObj a r₁ r₂ f α β c (Function.update (step j.val) j t) -
        gradB a r₁ r₂ f α β c b j * t
    have hφ_deriv : ∀ t ∈ Set.uIcc (b j) (b' j),
        HasDerivWithinAt φ (gradB a r₁ r₂ f α β c (Function.update (step j.val) j t) j -
          gradB a r₁ r₂ f α β c b j) (Set.uIcc (b j) (b' j)) t := fun t ht ↦ by
      let y := Function.update (step j.val) j t
      have hy_dist : dist y b < min δ₀ δ₁ := by
        rw [dist_eq_norm]; exact (hstep_ball j t ht).trans_lt hdist
      have hy_U : y ∈ U := hballU (by
        rw [Metric.mem_ball]; exact hy_dist.trans_le (min_le_left _ _))
      have hyj_Ioo : y j ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by simpa using hy_U.strictMono (Fin.succ_pos j.castSucc),
         by simpa using hy_U.strictMono (Fin.castSucc_lt_last j.succ)⟩
      have hyj_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 (y j) := Icc_mem_nhds hyj_Ioo.1 hyj_Ioo.2
      have hd1 := hasDerivAt_ritzParamObj_coordB ha_mem hr₁_mem hr₂_mem hf_int α β c hy_U j
        (ha.continuousAt hyj_nhds) (hr₁.continuousAt hyj_nhds)
        (hr₂.continuousAt hyj_nhds) (hf.continuousAt hyj_nhds)
      have hy_upd : Function.update y j = Function.update (step j.val) j := by
        ext s; dsimp only [y]; rw [Function.update_idem]
      have hd1' : HasDerivAt
          (fun s ↦ ritzParamObj a r₁ r₂ f α β c (Function.update (step j.val) j s))
          (gradB a r₁ r₂ f α β c y j) t := by
        have hyt : y j = t := Function.update_self j t (step j.val)
        rw [hy_upd, hyt] at hd1; exact hd1
      have hd2 : HasDerivAt (fun s : ℝ ↦ gradB a r₁ r₂ f α β c b j * s)
          (gradB a r₁ r₂ f α β c b j) t := by
        simpa using (hasDerivAt_id t).const_mul (gradB a r₁ r₂ f α β c b j)
      exact (hd1'.sub hd2).hasDerivWithinAt
    have hφ_norm : ∀ t ∈ Set.uIcc (b j) (b' j),
        ‖gradB a r₁ r₂ f α β c (Function.update (step j.val) j t) j -
          gradB a r₁ r₂ f α β c b j‖ ≤ ε / (n + 1 : ℝ) := fun t ht ↦ by
      rw [Real.norm_eq_abs]
      refine hballG ?_ j
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hstep_ball j t ht).trans_lt (hdist.trans_le (min_le_right _ _))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_norm
      (convex_uIcc _ _) right_mem_uIcc left_mem_uIcc
    have hφ_end : φ (b' j) - φ (b j) =
        ritzParamObj a r₁ r₂ f α β c (step (j.val + 1)) -
          ritzParamObj a r₁ r₂ f α β c (step j.val) -
          gradB a r₁ r₂ f α β c b j * (b' j - b j) := by
      have hupd_b : Function.update (step j.val) j (b j) = step j.val := by
        rw [← hstep_at j, Function.update_eq_self]
      dsimp only [φ]; rw [hstep_upd j, hupd_b]; ring
    rw [norm_sub_rev, hφ_end, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_sub_comm, ← Real.norm_eq_abs]; simpa [h] using norm_le_pi_norm h j
  have htele : ritzParamObj a r₁ r₂ f α β c b' - ritzParamObj a r₁ r₂ f α β c b -
      (∑ j : Fin n, gradB a r₁ r₂ f α β c b j •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)) h =
      ∑ j : Fin n, (ritzParamObj a r₁ r₂ f α β c (step (j.val + 1)) -
        ritzParamObj a r₁ r₂ f α β c (step j.val) -
        gradB a r₁ r₂ f α β c b j * (b' j - b j)) := by
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, h,
      Pi.sub_apply]
    have hsum_tele : ∑ j : Fin n, (ritzParamObj a r₁ r₂ f α β c (step (j.val + 1)) -
        ritzParamObj a r₁ r₂ f α β c (step j.val)) =
        ritzParamObj a r₁ r₂ f α β c b' - ritzParamObj a r₁ r₂ f α β c b := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦
        ritzParamObj a r₁ r₂ f α β c (step (k + 1)) - ritzParamObj a r₁ r₂ f α β c (step k)),
        Finset.sum_range_sub (fun k ↦ ritzParamObj a r₁ r₂ f α β c (step k)),
        hstep_n, hstep_zero]
    rw [← hsum_tele, ← Finset.sum_sub_distrib]
  rw [Real.norm_eq_abs, htele]
  calc |∑ j : Fin n, (ritzParamObj a r₁ r₂ f α β c (step (j.val + 1)) -
          ritzParamObj a r₁ r₂ f α β c (step j.val) -
          gradB a r₁ r₂ f α β c b j * (b' j - b j))|
      ≤ ∑ j : Fin n, |ritzParamObj a r₁ r₂ f α β c (step (j.val + 1)) -
          ritzParamObj a r₁ r₂ f α β c (step j.val) -
          gradB a r₁ r₂ f α β c b j * (b' j - b j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (ε / (n + 1 : ℝ)) * ‖h‖ := Finset.sum_le_sum fun j _ ↦ hcoord_bound j
    _ = ((n : ℝ) / (n + 1 : ℝ)) * (ε * ‖h‖) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (ε * ‖h‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε.le (norm_nonneg h))
        rw [div_le_one (by positivity)]; linarith
    _ = ε * ‖b' - b‖ := by dsimp only [h]; ring

/-! ### 3. Inactive-Neuron Degeneracy, Cubic Linearization, and Stationarity Witness -/

/-- If the `(j + 1)`-st ReLU weight `c j.succ` vanishes, the corresponding breakpoint optimality
component `gradB ... j` vanishes identically. -/
theorem gradB_eq_zero_of_coeff_eq_zero {n : ℕ} (a r₁ r₂ f : ℝ → ℝ) (α β : ℝ)
    {c : Fin (n + 1) → ℝ} (b : Fin n → ℝ) {j : Fin n} (hc : c j.succ = 0) :
    gradB a r₁ r₂ f α β c b j = 0 := by
  rw [gradB_apply, hc, zero_mul]

/-- When `c j.succ = 0`, the `(j + 1)`-st neuron does not contribute to `u_n`, so
`paramReLU α c b` is invariant under varying `b j`. -/
theorem paramReLU_update_eq_of_coeff_eq_zero {n : ℕ} (α : ℝ) {c : Fin (n + 1) → ℝ}
    (b : Fin n → ℝ) {j : Fin n} (hc : c j.succ = 0) (t : ℝ) :
    paramReLU α c (Function.update b j t) = paramReLU α c b := by
  refine (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := (2 : ENNReal)) zero_lt_one
    (absolutelyContinuousOnInterval_reluExpansion _ _)
    (memLp_deriv_reluExpansion _ _)).unique
    (fun x ↦ by rw [← h1Rep_def, paramReLU_def]; exact h1Rep_shallowReLUH1 _ _ x) fun x ↦ ?_
  rw [← h1Rep_def, paramReLU_def, h1Rep_shallowReLUH1]
  rw [FreeKnotSpline.reluExpansion_eq_add_sum, FreeKnotSpline.reluExpansion_eq_add_sum,
    mkCoeffVec_zero]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = j.succ
  · subst hi; rw [mkCoeffVec_succ, hc, zero_mul, zero_mul]
  · have hne : i.castSucc ≠ j.castSucc.succ := fun h ↦
      hi (Fin.ext (by simpa using congrArg Fin.val h))
    rw [mkKnotVec_update, Function.update_of_ne hne]

/-- Cubic splitting identity `u³ = (u³ - u) + u` underlying the lagged linearization of the
nonlinear reaction term. -/
theorem cubic_linearization_identity (u : ℝ) : u ^ 3 = (u ^ 3 - u) + u := by ring

/-- Explicit stationary parameter witness: for `a = r₁ = r₂ = 1`, `β = 1`,
`f(x) = (α + x)³ + (α + x)`, uniform interior knots `b`, and `c = (1, 0, ..., 0)`,
`isStationaryParams` holds. -/
theorem linearStationaryParams_exists (n : ℕ) (α : ℝ) :
    let f : ℝ → ℝ := fun x ↦ (α + x) ^ 3 + (α + x)
    ∃ (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ),
      Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 ∧
      isStationaryParams (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) f α 1 c b := by
  intro f
  let b : Fin n → ℝ := fun i ↦ FreeKnotSpline.uniformKnots 0 1 n i.castSucc.succ
  let c : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hsub : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1 := by
    have hb_eq : mkKnotVec b = FreeKnotSpline.uniformKnots 0 1 n := by
      ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
      · exact (mkKnotVec_zero b).trans (FreeKnotSpline.uniformKnots_zero 0 1 n).symm
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [Fin.succ_last, mkKnotVec_last, FreeKnotSpline.uniformKnots_last]
        · exact mkKnotVec_interior b i
    exact hb_eq ▸ FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots zero_lt_one n
  refine ⟨c, b, hsub, ?_, ?_⟩
  · ext i; rw [gradC_apply, Pi.zero_apply]
    have hki : mkKnotVec b i.castSucc ∈ Set.Icc (0 : ℝ) 1 := mkKnotVec_mem_Icc hsub i.castSucc
    have hstiff : (stiffMatFull (fun _ ↦ 1) b *ᵥ c) i = 1 - mkKnotVec b i.castSucc := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [c, hk])
        (by simp), stiffMatFull_apply]
      have hc0 : c 0 = 1 := by simp [c]
      rw [hc0, mul_one]
      have hnull : ∀ᵐ x ∂μ₀, x ≠ mkKnotVec b i.castSucc := ae_iff.mpr (by
        rw [show {x : ℝ | ¬ x ≠ mkKnotVec b i.castSucc} = {mkKnotVec b i.castSucc} by ext; simp,
          μ₀, Measure.restrict_apply (MeasurableSet.singleton _)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton _))
      have hae : (fun x ↦ (1 : ℝ) * heavisideFull b i x * heavisideFull b 0 x) =ᵐ[μ₀]
          Set.indicator (Set.Ioo (mkKnotVec b i.castSucc) 1) (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hnull] with x hx hxne
        have h0 : heavisideFull b 0 x = 1 := by
          rw [heavisideFull_apply, Fin.castSucc_zero, mkKnotVec_zero, sub_zero,
            heaviside_of_pos hx.1]
        by_cases hxi : mkKnotVec b i.castSucc < x
        · rw [heavisideFull_apply, heaviside_of_pos (sub_pos.mpr hxi), h0, mul_one, mul_one,
            Set.indicator_of_mem (show x ∈ Set.Ioo (mkKnotVec b i.castSucc) 1 from ⟨hxi, hx.2⟩)]
        · have hlt : x < mkKnotVec b i.castSucc := lt_of_le_of_ne (not_lt.mp hxi) hxne
          have hnot : x ∉ Set.Ioo (mkKnotVec b i.castSucc) 1 := fun h ↦ not_lt.mpr hlt.le h.1
          rw [Set.indicator_of_notMem hnot, heavisideFull_apply,
            heaviside_of_neg (sub_neg.mpr hlt), mul_zero, zero_mul]
      rw [iInt_congr_ae hae, iInt_eq, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hki.1 le_rfl)]
      simp [sub_nonneg.mpr hki.2]
    have hreact : (∫ x in (0 : ℝ)..1,
        reactionHat (fun _ ↦ 1) (fun _ ↦ 1)
          (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) x *
          reluBasisFull b i x) = loadVecFull f b i := by
      rw [loadVecFull_apply]
      refine iInt_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)
      have hexp : FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x = α + x := by
        rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero,
          Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [c, hk]) (by simp)]
        have hc1 : mkCoeffVec α c (0 : Fin (n + 1)).succ = 1 := by rw [mkCoeffVec_succ]; simp [c]
        rw [hc1, Fin.castSucc_zero, mkKnotVec_zero, sub_zero,
          FreeKnotSpline.relu_of_nonneg hx.1.le, one_mul]
      dsimp only [f]; rw [reactionHat_def, hexp]; ring
    rw [hstiff, hreact, boundaryVec_eq_one_sub hki.2]; ring
  · ext j; rw [Pi.zero_apply]
    exact gradB_eq_zero_of_coeff_eq_zero _ _ _ _ _ _ b (by simp [c])

end Papers.arxiv_2610_17553
