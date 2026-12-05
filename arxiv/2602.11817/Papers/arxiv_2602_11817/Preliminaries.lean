module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "Third-Order Dynamical
   Systems for Generalized Inverse Mixed Variational Inequality Problems", arXiv:2602.11817 (v1),
   https://arxiv.org/abs/2602.11817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11817.Operators
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Preliminaries for Third-Order Dynamical Systems for GIMVIPs

Re-exports `Papers.arxiv_2602_11817.Operators` and develops local absolute continuity,
iterated integration by parts, third-order ODE global well-posedness and smooth bootstrap, and
forward difference calculus for Nam Van Tran, *Third-Order Dynamical Systems for Generalized
Inverse Mixed Variational Inequality Problems* (`arXiv:2602.11817v1`). All results are proved in
standard Lean axioms.

## Main declarations

* `IsAbsContIntegralOn`, `IsLocallyAbsContIntegralOn`, `IsLocallyAbsContOn`, `IsLocallyAbsCont`,
  `IsAbsContIntegralOn.ae_hasDerivAt`, `integral_exp_mul_iteratedDerivWithin_eq`,
  `integral_exp_sub_mul_iteratedDerivWithin_eq`.
* `IsStrongGlobalSolution`, `thirdOrderVectorField`, `lipschitzWith_thirdOrderVectorField`,
  `thirdOrderOde_iff_firstOrderOde`, `strongGlobalTrajectory`,
  `contDiff_three_strongGlobalTrajectory`, `isStrongGlobalSolution_strongGlobalTrajectory`,
  `IsStrongGlobalSolution.bootstrap`, `existsUnique_strongGlobalSolution`.
* `fwdDiff`, `fwdDiff_one_inner`, `pow_succ_smul_fwdDiff_one`, `fwdDiff_one_norm_sq`,
  `IsDiscreteThirdOrderSol`, `isDiscreteThirdOrderSol_iff_recurrence`, `discreteTrajectory`,
  `isDiscreteThirdOrderSol_iff_doubleMomentum`.

## Source correspondence

Read against `third-order_GIMVIPs_-_v3.tex`:

* Section 2.2 (lines 295–316, Prop. 2.7 `\label{md2.8}`): `IsAbsContIntegralOn`,
  `IsLocallyAbsCont`, `IsAbsContIntegralOn.ae_hasDerivAt`,
  `integral_exp_mul_iteratedDerivWithin_eq`, `integral_exp_sub_mul_iteratedDerivWithin_eq`.
* Section 2.3 (lines 318–338 and 373–412, eq. `(4)` `\label{pt2.1}`, Def. 2.8, Prop. 2.10, Thm
  2.11): `IsStrongGlobalSolution`, `thirdOrderVectorField`, `lipschitzWith_thirdOrderVectorField`,
  `thirdOrderOde_iff_firstOrderOde`, `strongGlobalTrajectory`,
  `isStrongGlobalSolution_strongGlobalTrajectory`, `IsStrongGlobalSolution.bootstrap`,
  `existsUnique_strongGlobalSolution`.
* Section 2.4 (lines 414–464, Rmk 2.12 `\label{rm2.12}`, eqs. `(9)–(10)` `\label{pt2.2}`–
  `\label{pt2.3}`, Prop. 2.13, Rmk 2.14): `fwdDiff`, `fwdDiff_one_inner`,
  `pow_succ_smul_fwdDiff_one`, `fwdDiff_one_norm_sq`, `IsDiscreteThirdOrderSol`,
  `isDiscreteThirdOrderSol_iff_recurrence`, `discreteTrajectory`,
  `isDiscreteThirdOrderSol_iff_doubleMomentum`.

## Formalization Notes

See `Operators` for source discrepancies on generalized projections and residual
estimates.
-/

@[expose] public section

namespace Papers.arxiv_2602_11817

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### Local Absolute Continuity and Iterated Integration by Parts -/

section AbsContAndIBP

section AbsContDefs

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Integral-representation absolute continuity on `[d₁, d₂]`. -/
def IsAbsContIntegralOn (b : ℝ → H) (d₁ d₂ : ℝ) : Prop :=
  ∃ z : ℝ → H, IntervalIntegrable z MeasureTheory.volume d₁ d₂ ∧
    ∀ t ∈ Set.Icc d₁ d₂, b t = b d₁ + ∫ s in d₁..t, z s

/-- Definitional equality for `IsAbsContIntegralOn`. -/
theorem isAbsContIntegralOn_def (b : ℝ → H) (d₁ d₂ : ℝ) : IsAbsContIntegralOn b d₁ d₂ =
    (∃ z : ℝ → H, IntervalIntegrable z MeasureTheory.volume d₁ d₂ ∧
      ∀ t ∈ Set.Icc d₁ d₂, b t = b d₁ + ∫ s in d₁..t, z s) := rfl

/-- Logical equivalence unfolding `IsAbsContIntegralOn`. -/
@[simp, grind =] theorem isAbsContIntegralOn_iff {b : ℝ → H} {d₁ d₂ : ℝ} :
    IsAbsContIntegralOn b d₁ d₂ ↔ ∃ z : ℝ → H, IntervalIntegrable z MeasureTheory.volume d₁ d₂ ∧
      ∀ t ∈ Set.Icc d₁ d₂, b t = b d₁ + ∫ s in d₁..t, z s := Iff.rfl

/-- Local integral-representation absolute continuity on `[t₀, +∞)`. -/
def IsLocallyAbsContIntegralOn (t₀ : ℝ) (b : ℝ → H) : Prop :=
  ∀ d₁ d₂ : ℝ, t₀ ≤ d₁ → d₁ ≤ d₂ → IsAbsContIntegralOn b d₁ d₂

/-- Definitional equality for `IsLocallyAbsContIntegralOn`. -/
theorem isLocallyAbsContIntegralOn_def (t₀ : ℝ) (b : ℝ → H) : IsLocallyAbsContIntegralOn t₀ b =
    (∀ d₁ d₂ : ℝ, t₀ ≤ d₁ → d₁ ≤ d₂ → IsAbsContIntegralOn b d₁ d₂) := rfl

/-- Logical equivalence unfolding `IsLocallyAbsContIntegralOn`. -/
@[simp, grind =] theorem isLocallyAbsContIntegralOn_iff {t₀ : ℝ} {b : ℝ → H} :
    IsLocallyAbsContIntegralOn t₀ b ↔
      ∀ d₁ d₂ : ℝ, t₀ ≤ d₁ → d₁ ≤ d₂ → IsAbsContIntegralOn b d₁ d₂ := Iff.rfl

end

variable {H : Type*} [NormedAddCommGroup H]

/-- Metric local absolute continuity on `[t₀, +∞)`. -/
def IsLocallyAbsContOn (t₀ : ℝ) (b : ℝ → H) : Prop :=
  ∀ d₁ d₂ : ℝ, t₀ ≤ d₁ → d₁ ≤ d₂ → AbsolutelyContinuousOnInterval b d₁ d₂

/-- Definitional equality for `IsLocallyAbsContOn`. -/
theorem isLocallyAbsContOn_def (t₀ : ℝ) (b : ℝ → H) : IsLocallyAbsContOn t₀ b =
    (∀ d₁ d₂ : ℝ, t₀ ≤ d₁ → d₁ ≤ d₂ → AbsolutelyContinuousOnInterval b d₁ d₂) := rfl

/-- Logical equivalence unfolding `IsLocallyAbsContOn`. -/
@[simp, grind =] theorem isLocallyAbsContOn_iff {t₀ : ℝ} {b : ℝ → H} :
    IsLocallyAbsContOn t₀ b ↔
      ∀ d₁ d₂ : ℝ, t₀ ≤ d₁ → d₁ ≤ d₂ → AbsolutelyContinuousOnInterval b d₁ d₂ := Iff.rfl

/-- Metric local absolute continuity on `[0, +∞)`. -/
def IsLocallyAbsCont (b : ℝ → H) : Prop := IsLocallyAbsContOn 0 b

/-- Definitional equality for `IsLocallyAbsCont`. -/
theorem isLocallyAbsCont_def (b : ℝ → H) : IsLocallyAbsCont b = IsLocallyAbsContOn 0 b := rfl

/-- Logical equivalence unfolding `IsLocallyAbsCont`. -/
@[simp, grind =] theorem isLocallyAbsCont_iff {b : ℝ → H} :
    IsLocallyAbsCont b ↔ IsLocallyAbsContOn 0 b := Iff.rfl

end AbsContDefs

section AbsContLemmas
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Continuity of an integral-representation absolutely continuous curve on `[d₁, d₂]`. -/
theorem IsAbsContIntegralOn.continuousOn {b : ℝ → H} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂)
    (hb : IsAbsContIntegralOn b d₁ d₂) : ContinuousOn b (Set.Icc d₁ d₂) := by
  obtain ⟨z, hz, hrep⟩ := hb
  exact (continuousOn_const.add <| by simpa only [uIcc_of_le hd] using
    intervalIntegral.continuousOn_primitive_interval' hz Set.left_mem_uIcc).congr hrep

/-- Almost-everywhere differentiability on `(d₁, d₂)` with derivative agreeing a.e. with `z`. -/
theorem IsAbsContIntegralOn.ae_hasDerivAt [CompleteSpace H] {b : ℝ → H} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂)
    {z : ℝ → H} (hz : IntervalIntegrable z MeasureTheory.volume d₁ d₂)
    (hrep : ∀ t ∈ Set.Icc d₁ d₂, b t = b d₁ + ∫ s in d₁..t, z s) :
    ∀ᵐ t : ℝ, t ∈ Set.Ioo d₁ d₂ → HasDerivAt b (z t) t := by
  filter_upwards [hz.ae_hasDerivAt_integral] with t ht ht_mem
  have ht_uIcc : t ∈ uIcc d₁ d₂ := by rw [uIcc_of_le hd]; exact Set.Ioo_subset_Icc_self ht_mem
  refine ((ht ht_uIcc d₁ Set.left_mem_uIcc).const_add (b d₁)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht_mem.1 ht_mem.2] with x hx; exact hrep x hx

/-- Bochner-integral representation in terms of `derivWithin b (Set.Ici t₀)` on `[d₁, d₂]`. -/
theorem IsAbsContIntegralOn.eq_add_integral_derivWithin [CompleteSpace H] {t₀ d₁ d₂ : ℝ}
    (ht₀ : t₀ ≤ d₁) (hd : d₁ < d₂) {b : ℝ → H} (hb : IsAbsContIntegralOn b d₁ d₂) :
    IntervalIntegrable (derivWithin b (Set.Ici t₀)) MeasureTheory.volume d₁ d₂ ∧
      ∀ t ∈ Set.Icc d₁ d₂, b t = b d₁ + ∫ s in d₁..t, derivWithin b (Set.Ici t₀) s := by
  obtain ⟨z, hz, hrep⟩ := hb
  have hae := IsAbsContIntegralOn.ae_hasDerivAt hd.le hz hrep
  have hmem_nhds : ∀ s ∈ Set.Ioo d₁ d₂, Set.Ici t₀ ∈ 𝓝 s := fun s hs ↦
    mem_nhds_iff.mpr ⟨Set.Ioo d₁ d₂, fun y hy ↦ ht₀.trans hy.1.le, isOpen_Ioo, hs⟩
  have hderiv_ae : ∀ᵐ s : ℝ, s ∈ Set.Ioo d₁ d₂ → derivWithin b (Set.Ici t₀) s = z s := by
    filter_upwards [hae] with s hs hs_mem
    rw [derivWithin_of_mem_nhds (hmem_nhds s hs_mem), (hs hs_mem).deriv]
  have hcongr : z =ᵐ[MeasureTheory.volume.restrict (uIoc d₁ d₂)] derivWithin b (Set.Ici t₀) := by
    rw [uIoc_of_le hd.le, ← restrict_Ioo_eq_restrict_Ioc]
    change ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo d₁ d₂), z s = derivWithin b (Set.Ici t₀) s
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    exact hderiv_ae.mono fun s hs hmem ↦ (hs hmem).symm
  refine ⟨hz.congr_ae hcongr, fun t ht ↦ ?_⟩
  rw [hrep t ht]; congr 1; apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff]
  filter_upwards [hderiv_ae, hne] with s hs hst hmem
  rw [uIoc_of_le ht.1] at hmem
  exact (hs ⟨hmem.1, (lt_of_le_of_ne hmem.2 hst).trans_le ht.2⟩).symm

/-- Differentiability within `[d₁, d₂]` with continuous derivative gives `IsAbsContIntegralOn`. -/
theorem isAbsContIntegralOn_of_hasDerivWithinAt [CompleteSpace H] {b b' : ℝ → H} {d₁ d₂ : ℝ}
    (hd : d₁ ≤ d₂) (hderiv : ∀ t ∈ Set.Icc d₁ d₂, HasDerivWithinAt b (b' t) (Set.Icc d₁ d₂) t)
    (hcont : ContinuousOn b' (Set.Icc d₁ d₂)) : IsAbsContIntegralOn b d₁ d₂ := by
  refine ⟨b', hcont.intervalIntegrable_of_Icc hd, fun t ht ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun x hx ↦ (hderiv x ⟨hx.1, hx.2.trans ht.2⟩).continuousWithinAt.mono
      (Set.Icc_subset_Icc_right ht.2))
    (fun x hx ↦ (hderiv x ⟨hx.1.le, hx.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2)))
    ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  rw [hftc]; abel

/-- Equivalence of `IsAbsContIntegralOn` and `AbsolutelyContinuousOnInterval` for real maps. -/
theorem isAbsContIntegralOn_real_iff_absolutelyContinuousOnInterval {b : ℝ → ℝ} {d₁ d₂ : ℝ}
    (hd : d₁ ≤ d₂) :
    IsAbsContIntegralOn b d₁ d₂ ↔ AbsolutelyContinuousOnInterval b d₁ d₂ := by
  refine ⟨fun ⟨z, hz, hrep⟩ ↦ ?_, fun hb ↦ ⟨deriv b, hb.intervalIntegrable_deriv, fun t ht ↦ ?_⟩⟩
  · exact (((LipschitzWith.const (b d₁)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hz.absolutelyContinuousOnInterval_intervalIntegral (c := d₁) (by simp))).congr
        fun t ht ↦ by rw [uIcc_of_le hd] at ht; exact (hrep t ht).symm
  · have hsub : AbsolutelyContinuousOnInterval b d₁ t := hb.mono (by
      rw [uIcc_of_le hd, uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)
    linarith [hsub.integral_deriv_eq_sub]

end AbsContLemmas

/-- **Iterated integration by parts with an exponential weight**. -/
theorem integral_exp_mul_iteratedDerivWithin_eq {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {a s ν : ℝ}
    (hsub : uIcc a s ⊆ S) (n : ℕ) {z : ℝ → ℝ} (hz : ContDiffOn ℝ n z S) :
    (∫ t in a..s, Real.exp (t * ν) * iteratedDerivWithin n z S t) =
      Real.exp (s * ν) *
          (∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDerivWithin j z S s) +
        (-ν) ^ n * (∫ t in a..s, Real.exp (t * ν) * z t) -
        Real.exp (a * ν) *
          (∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDerivWithin j z S a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn : ContDiffOn ℝ n z S := hz.of_le (by exact_mod_cast Nat.le_succ n)
    have hu : ∀ t ∈ uIcc a s,
        HasDerivWithinAt (fun x ↦ Real.exp (x * ν)) (ν * Real.exp (t * ν)) (uIcc a s) t :=
      fun t _ ↦ by
        simpa only [Function.comp_def, id_eq, one_mul, mul_comm (Real.exp (t * ν)) ν] using
          ((hasDerivAt_id t).mul_const ν).exp.hasDerivWithinAt (s := uIcc a s)
    have hv : ∀ t ∈ uIcc a s, HasDerivWithinAt (iteratedDerivWithin n z S)
        (iteratedDerivWithin (n + 1) z S t) (uIcc a s) t := fun t ht ↦ by
      rw [iteratedDerivWithin_succ]
      exact ((hz.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self n)
        hS) t (hsub ht)).hasDerivWithinAt.mono hsub
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv
      ((Continuous.mul continuous_const (by fun_prop)).intervalIntegrable a s)
      (((hz.continuousOn_iteratedDerivWithin le_rfl hS).mono hsub).intervalIntegrable)
    have hpull : (∫ t in a..s, (ν * Real.exp (t * ν)) * iteratedDerivWithin n z S t) =
        ν * ∫ t in a..s, Real.exp (t * ν) * iteratedDerivWithin n z S t := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul ν _
    have hexp_sum (x : ℝ) :
        (∑ j ∈ Finset.range (n + 1), (-ν) ^ (n - j) * iteratedDerivWithin j z S x) =
          iteratedDerivWithin n z S x +
            (-ν) * ∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDerivWithin j z S x := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [show (-ν) ^ (n - j) = (-ν) * (-ν) ^ (n - 1 - j) by
        rw [← pow_succ', show n - 1 - j + 1 = n - j by omega]]
      ring
    simp only [Nat.add_sub_cancel]
    rw [hibp, hpull, ih hzn, hexp_sum s, hexp_sum a, pow_succ']; ring

/-- Global `ContDiff` version of iterated integration by parts with an exponential weight. -/
theorem integral_exp_mul_iteratedDeriv_eq (a s ν : ℝ) (n : ℕ) {z : ℝ → ℝ} (hz : ContDiff ℝ n z) :
    (∫ t in a..s, Real.exp (t * ν) * iteratedDeriv n z t) =
      Real.exp (s * ν) *
          (∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDeriv j z s) +
        (-ν) ^ n * (∫ t in a..s, Real.exp (t * ν) * z t) -
        Real.exp (a * ν) *
          (∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDeriv j z a) := by
  simpa only [iteratedDerivWithin_univ] using
    integral_exp_mul_iteratedDerivWithin_eq uniqueDiffOn_univ (Set.subset_univ _) n hz.contDiffOn

/-- Shifted iterated integration by parts with weight `exp (ν * (t - t₀))`. -/
theorem integral_exp_sub_mul_iteratedDerivWithin_eq {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {t₀ a s ν : ℝ} (hsub : uIcc a s ⊆ S) (n : ℕ) {z : ℝ → ℝ} (hz : ContDiffOn ℝ n z S) :
    (∫ t in a..s, Real.exp (ν * (t - t₀)) * iteratedDerivWithin n z S t) =
      Real.exp (ν * (s - t₀)) *
          (∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDerivWithin j z S s) +
        (-ν) ^ n * (∫ t in a..s, Real.exp (ν * (t - t₀)) * z t) -
        Real.exp (ν * (a - t₀)) *
          (∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDerivWithin j z S a) := by
  have heq_int (f : ℝ → ℝ) : (fun t ↦ Real.exp (ν * (t - t₀)) * f t) =
      fun t ↦ Real.exp (-(t₀ * ν)) * (Real.exp (t * ν) * f t) := by
    ext t; rw [← mul_assoc, ← Real.exp_add, show -(t₀ * ν) + t * ν = ν * (t - t₀) by ring]
  have hexp (x : ℝ) : Real.exp (-(t₀ * ν)) * Real.exp (x * ν) = Real.exp (ν * (x - t₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [heq_int, heq_int, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_iteratedDerivWithin_eq hS hsub n hz, mul_sub, mul_add]
  have h1 : Real.exp (-(t₀ * ν)) * (Real.exp (s * ν) *
      ∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDerivWithin j z S s) =
      Real.exp (ν * (s - t₀)) *
      ∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDerivWithin j z S s := by
    rw [← mul_assoc, hexp]
  have h2 : Real.exp (-(t₀ * ν)) * (Real.exp (a * ν) *
      ∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDerivWithin j z S a) =
      Real.exp (ν * (a - t₀)) *
      ∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDerivWithin j z S a := by
    rw [← mul_assoc, hexp]
  rw [h1, h2]; ring

end AbsContAndIBP

/-! ### Third-Order ODE System, Well-Posedness, and Bootstrap -/

section ThirdOrderODE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strong global solution of the third-order GIMVI dynamical system on `[t₀, +∞)`. -/
def IsStrongGlobalSolution (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ t₀ : ℝ) (v₀ v₁ v₂ : H) (w : ℝ → H) : Prop :=
  (∀ j ∈ ({0, 1, 2} : Set ℕ),
    IsLocallyAbsContIntegralOn t₀ (iteratedDerivWithin j w (Set.Ici t₀))) ∧
  (∀ j ∈ ({0, 1, 2, 3} : Set ℕ),
    IsLocallyAbsContOn t₀ (iteratedDerivWithin j w (Set.Ici t₀))) ∧
  (∀ᵐ t : ℝ, t₀ ≤ t →
    iteratedDerivWithin 3 w (Set.Ici t₀) t +
      a₂ • iteratedDerivWithin 2 w (Set.Ici t₀) t +
      a₁ • iteratedDerivWithin 1 w (Set.Ici t₀) t +
      a₀ • gimviResidual Ω F g h γ (w t) = 0) ∧
  w t₀ = v₀ ∧ iteratedDerivWithin 1 w (Set.Ici t₀) t₀ = v₁ ∧
    iteratedDerivWithin 2 w (Set.Ici t₀) t₀ = v₂

/-- Definitional equality for `IsStrongGlobalSolution`. -/
theorem isStrongGlobalSolution_def (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ t₀ : ℝ) (v₀ v₁ v₂ : H) (w : ℝ → H) :
    IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w =
      ((∀ j ∈ ({0, 1, 2} : Set ℕ),
          IsLocallyAbsContIntegralOn t₀ (iteratedDerivWithin j w (Set.Ici t₀))) ∧
        (∀ j ∈ ({0, 1, 2, 3} : Set ℕ),
          IsLocallyAbsContOn t₀ (iteratedDerivWithin j w (Set.Ici t₀))) ∧
        (∀ᵐ t : ℝ, t₀ ≤ t →
          iteratedDerivWithin 3 w (Set.Ici t₀) t +
            a₂ • iteratedDerivWithin 2 w (Set.Ici t₀) t +
            a₁ • iteratedDerivWithin 1 w (Set.Ici t₀) t +
            a₀ • gimviResidual Ω F g h γ (w t) = 0) ∧
        w t₀ = v₀ ∧ iteratedDerivWithin 1 w (Set.Ici t₀) t₀ = v₁ ∧
          iteratedDerivWithin 2 w (Set.Ici t₀) t₀ = v₂) := rfl

/-- Logical equivalence unfolding `IsStrongGlobalSolution`. -/
@[simp, grind =] theorem isStrongGlobalSolution_iff {Ω : Set H} {F g : H → H} {h : H → EReal}
    {γ a₀ a₁ a₂ t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H} :
    IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w ↔
      (∀ j ∈ ({0, 1, 2} : Set ℕ),
          IsLocallyAbsContIntegralOn t₀ (iteratedDerivWithin j w (Set.Ici t₀))) ∧
        (∀ j ∈ ({0, 1, 2, 3} : Set ℕ),
          IsLocallyAbsContOn t₀ (iteratedDerivWithin j w (Set.Ici t₀))) ∧
        (∀ᵐ t : ℝ, t₀ ≤ t →
          iteratedDerivWithin 3 w (Set.Ici t₀) t +
            a₂ • iteratedDerivWithin 2 w (Set.Ici t₀) t +
            a₁ • iteratedDerivWithin 1 w (Set.Ici t₀) t +
            a₀ • gimviResidual Ω F g h γ (w t) = 0) ∧
        w t₀ = v₀ ∧ iteratedDerivWithin 1 w (Set.Ici t₀) t₀ = v₁ ∧
          iteratedDerivWithin 2 w (Set.Ici t₀) t₀ = v₂ := Iff.rfl

/-- First-order reduction vector field `Φ` on `TripleSpace H`. -/
noncomputable def thirdOrderVectorField (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (v : TripleSpace H) : TripleSpace H :=
  tripleMk (v 1) (v 2) (-a₁ • v 1 - a₂ • v 2 - a₀ • gimviResidual Ω F g h γ (v 0))

/-- Definitional equality for `thirdOrderVectorField`. -/
theorem thirdOrderVectorField_def (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (v : TripleSpace H) :
    thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v =
      tripleMk (v 1) (v 2) (-a₁ • v 1 - a₂ • v 2 - a₀ • gimviResidual Ω F g h γ (v 0)) := rfl

/-- Zeroth coordinate of `thirdOrderVectorField`. -/
@[simp] theorem thirdOrderVectorField_apply_zero (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (v : TripleSpace H) :
    thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v 0 = v 1 := rfl

/-- First coordinate of `thirdOrderVectorField`. -/
@[simp] theorem thirdOrderVectorField_apply_one (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (v : TripleSpace H) :
    thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v 1 = v 2 := rfl

/-- Second coordinate of `thirdOrderVectorField`. -/
@[simp] theorem thirdOrderVectorField_apply_two (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (v : TripleSpace H) :
    thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v 2 =
      -a₁ • v 1 - a₂ • v 2 - a₀ • gimviResidual Ω F g h γ (v 0) := rfl

/-- Sharp norm Lipschitz estimate for `thirdOrderVectorField`. -/
theorem norm_thirdOrderVectorField_sub_le [CompleteSpace H] (Ω : Set H) (F g : H → H)
    (h : H → EReal) (hφ : TauCeti.IsProper (constrainedCost Ω h))
    (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (constrainedCost Ω h))
    {η β γ : ℝ} (hF : ∀ x y : H, ‖F x - F y‖ ≤ η * ‖x - y‖)
    (hg : ∀ x y : H, ‖g x - g y‖ ≤ β * ‖x - y‖) (hγ : 0 < γ) (a₀ a₁ a₂ : ℝ)
    (u v : TripleSpace H) :
    ‖thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ u -
        thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v‖ ≤
      Real.sqrt (1 + (a₁ ^ 2 + a₂ ^ 2 + a₀ ^ 2) * (1 + (2 * η + γ * β) ^ 2)) * ‖u - v‖ := by
  set L := 2 * η + γ * β
  have hres := norm_gimviResidual_sub_le hφ hconv hlsc hF hg hγ (u 0) (v 0)
  have hdiff2 :
      ‖(thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ u -
          thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v) 2‖ ≤
        |a₁| * ‖u 1 - v 1‖ + |a₂| * ‖u 2 - v 2‖ + |a₀| * ‖gimviResidual Ω F g h γ (u 0) -
          gimviResidual Ω F g h γ (v 0)‖ := by
    have hre : (thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ u -
          thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v) 2 = (-a₁) • (u 1 - v 1) +
        (-a₂) • (u 2 - v 2) + (-a₀) • (gimviResidual Ω F g h γ (u 0) -
          gimviResidual Ω F g h γ (v 0)) := by
      simp only [PiLp.sub_apply, thirdOrderVectorField_apply_two, smul_sub, neg_smul]; abel
    rw [hre]; refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans_eq ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_neg]
  have hcs : (|a₁| * ‖u 1 - v 1‖ + |a₂| * ‖u 2 - v 2‖ +
      |a₀| * ‖gimviResidual Ω F g h γ (u 0) - gimviResidual Ω F g h γ (v 0)‖) ^ 2 ≤
      (a₁ ^ 2 + a₂ ^ 2 + a₀ ^ 2) * (‖u 1 - v 1‖ ^ 2 + ‖u 2 - v 2‖ ^ 2 +
        ‖gimviResidual Ω F g h γ (u 0) - gimviResidual Ω F g h γ (v 0)‖ ^ 2) := by
    have hs1 := sq_nonneg (|a₁| * ‖u 2 - v 2‖ - |a₂| * ‖u 1 - v 1‖)
    have hs2 := sq_nonneg (|a₁| * ‖gimviResidual Ω F g h γ (u 0) - gimviResidual Ω F g h γ (v 0)‖ -
      |a₀| * ‖u 1 - v 1‖)
    have hs3 := sq_nonneg (|a₂| * ‖gimviResidual Ω F g h γ (u 0) - gimviResidual Ω F g h γ (v 0)‖ -
      |a₀| * ‖u 2 - v 2‖)
    rw [← sq_abs a₁, ← sq_abs a₂, ← sq_abs a₀]; nlinarith
  have hres_sq : ‖gimviResidual Ω F g h γ (u 0) - gimviResidual Ω F g h γ (v 0)‖ ^ 2 ≤
      L ^ 2 * ‖u 0 - v 0‖ ^ 2 := by
    nlinarith [norm_nonneg (gimviResidual Ω F g h γ (u 0) - gimviResidual Ω F g h γ (v 0))]
  have hnorm_uv := norm_sq_tripleSpace (u - v); simp only [PiLp.sub_apply] at hnorm_uv
  have hsum : ‖u 1 - v 1‖ ^ 2 + ‖u 2 - v 2‖ ^ 2 +
      ‖gimviResidual Ω F g h γ (u 0) - gimviResidual Ω F g h γ (v 0)‖ ^ 2 ≤
      (1 + L ^ 2) * ‖u - v‖ ^ 2 := by
    rw [hnorm_uv]; nlinarith [sq_nonneg ‖u 1 - v 1‖, sq_nonneg ‖u 2 - v 2‖, sq_nonneg L]
  have h2_sq : ‖(thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ u -
      thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v) 2‖ ^ 2 ≤
      (a₁ ^ 2 + a₂ ^ 2 + a₀ ^ 2) * (1 + L ^ 2) * ‖u - v‖ ^ 2 :=
    ((pow_le_pow_left₀ (norm_nonneg _) hdiff2 2).trans hcs).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (by positivity))
  have htot : ‖thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ u -
      thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v‖ ^ 2 ≤
      (1 + (a₁ ^ 2 + a₂ ^ 2 + a₀ ^ 2) * (1 + L ^ 2)) * ‖u - v‖ ^ 2 := by
    rw [norm_sq_tripleSpace]
    have h01 : ‖(thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ u -
        thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v) 0‖ ^ 2 +
        ‖(thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ u -
          thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v) 1‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [norm_sq_tripleSpace]
      simp only [PiLp.sub_apply, thirdOrderVectorField_apply_zero, thirdOrderVectorField_apply_one]
      linarith [sq_nonneg ‖u 0 - v 0‖]
    linarith
  have hsqrt_sq : Real.sqrt (1 + (a₁ ^ 2 + a₂ ^ 2 + a₀ ^ 2) * (1 + L ^ 2)) ^ 2 =
      1 + (a₁ ^ 2 + a₂ ^ 2 + a₀ ^ 2) * (1 + L ^ 2) := Real.sq_sqrt (by positivity)
  have hsq_bnd : ‖thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ u -
      thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v‖ ^ 2 ≤
      (Real.sqrt (1 + (a₁ ^ 2 + a₂ ^ 2 + a₀ ^ 2) * (1 + L ^ 2)) * ‖u - v‖) ^ 2 := by
    rw [mul_pow, hsqrt_sq]; exact htot
  nlinarith [norm_nonneg (thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ u -
    thirdOrderVectorField Ω F g h γ a₀ a₁ a₂ v),
    mul_nonneg (Real.sqrt_nonneg (1 + (a₁ ^ 2 + a₂ ^ 2 + a₀ ^ 2) * (1 + L ^ 2)))
      (norm_nonneg (u - v))]

/-- Global Lipschitz witness for `thirdOrderVectorField`. -/
theorem lipschitzWith_thirdOrderVectorField [CompleteSpace H] (Ω : Set H) (F g : H → H)
    (h : H → EReal) (hφ : TauCeti.IsProper (constrainedCost Ω h))
    (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (constrainedCost Ω h))
    {η β γ : ℝ} (hF : ∀ x y : H, ‖F x - F y‖ ≤ η * ‖x - y‖)
    (hg : ∀ x y : H, ‖g x - g y‖ ≤ β * ‖x - y‖) (hγ : 0 < γ) (a₀ a₁ a₂ : ℝ) :
    LipschitzWith (Real.toNNReal
      (Real.sqrt (1 + (a₁ ^ 2 + a₂ ^ 2 + a₀ ^ 2) * (1 + (2 * η + γ * β) ^ 2))))
      (thirdOrderVectorField Ω F g h γ a₀ a₁ a₂) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact norm_thirdOrderVectorField_sub_le Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂ u v

/-- Coordinatewise `HasDerivWithinAt` equivalence on `TripleSpace H`. -/
theorem hasDerivWithinAt_tripleSpace_iff {f : ℝ → TripleSpace H} {f' : TripleSpace H}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' s t ↔ ∀ i : Fin 3, HasDerivWithinAt (fun r ↦ f r i) (f' i) s t := by
  refine ⟨fun hf i ↦ (PiLp.proj 2 (fun _ : Fin 3 ↦ H) i).hasFDerivAt.comp_hasDerivWithinAt t hf,
    fun hf ↦ ?_⟩
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ H)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.mpr hf)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, WithLp.toLp_ofLp] using hcomp

/-- Coordinatewise `HasDerivAt` equivalence on `TripleSpace H`. -/
theorem hasDerivAt_tripleSpace_iff {f : ℝ → TripleSpace H} {f' : TripleSpace H} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun r ↦ f r i) (f' i) t := by
  simp only [← hasDerivWithinAt_univ, hasDerivWithinAt_tripleSpace_iff]

/-- Equivalence between `C^3` solutions of the third-order ODE and `C^1` solutions of the
first-order system `Y' = thirdOrderVectorField ... Y` on `TripleSpace H`. -/
theorem thirdOrderOde_iff_firstOrderOde (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (w : ℝ → H) (hw : ContDiff ℝ 3 w) :
    (∀ t : ℝ, iteratedDeriv 3 w t + a₂ • iteratedDeriv 2 w t + a₁ • iteratedDeriv 1 w t +
        a₀ • gimviResidual Ω F g h γ (w t) = 0) ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ tripleMk (w s) (iteratedDeriv 1 w s) (iteratedDeriv 2 w s))
        (thirdOrderVectorField Ω F g h γ a₀ a₁ a₂
          (tripleMk (w t) (iteratedDeriv 1 w t) (iteratedDeriv 2 w t))) t := by
  have hd0 : ∀ t, HasDerivAt w (iteratedDeriv 1 w t) t := fun t ↦ by
    rw [iteratedDeriv_one]; exact (hw.differentiable (by decide) t).hasDerivAt
  have hd1 : ∀ t, HasDerivAt (iteratedDeriv 1 w) (iteratedDeriv 2 w t) t := fun t ↦ by
    rw [iteratedDeriv_succ (n := 1)]
    exact ((hw.differentiable_iteratedDeriv 1 (by decide)) t).hasDerivAt
  have hd2 : ∀ t, HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w t) t := fun t ↦ by
    rw [iteratedDeriv_succ (n := 2)]
    exact ((hw.differentiable_iteratedDeriv 2 (by decide)) t).hasDerivAt
  refine forall_congr' fun t ↦ ?_
  rw [hasDerivAt_tripleSpace_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Fin.isValue, tripleMk_apply_zero, tripleMk_apply_one, tripleMk_apply_two,
    thirdOrderVectorField_apply_zero, thirdOrderVectorField_apply_one,
    thirdOrderVectorField_apply_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  refine ⟨fun hode ↦ ⟨hd0 t, hd1 t, ?_⟩, fun ⟨_, _, h2⟩ ↦ ?_⟩
  · have h3 : iteratedDeriv 3 w t = -a₁ • iteratedDeriv 1 w t - a₂ • iteratedDeriv 2 w t -
        a₀ • gimviResidual Ω F g h γ (w t) := by
      rw [← sub_eq_zero]
      rw [show iteratedDeriv 3 w t - (-a₁ • iteratedDeriv 1 w t - a₂ • iteratedDeriv 2 w t -
          a₀ • gimviResidual Ω F g h γ (w t)) = iteratedDeriv 3 w t + a₂ • iteratedDeriv 2 w t +
          a₁ • iteratedDeriv 1 w t + a₀ • gimviResidual Ω F g h γ (w t) by module]
      exact hode
    rw [← h3]; exact hd2 t
  · rw [(hd2 t).unique h2]; module

/-- The canonical Cauchy–Picard global trajectory on `ℝ` for `(v₀, v₁, v₂)` at `t₀`. -/
noncomputable def strongGlobalTrajectory [CompleteSpace H] (Ω : Set H) (F g : H → H)
    (h : H → EReal) (hφ : TauCeti.IsProper (constrainedCost Ω h))
    (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (constrainedCost Ω h))
    {η β : ℝ} (hF : ∀ x y : H, ‖F x - F y‖ ≤ η * ‖x - y‖)
    (hg : ∀ x y : H, ‖g x - g y‖ ≤ β * ‖x - y‖) {γ : ℝ} (hγ : 0 < γ)
    (a₀ a₁ a₂ t₀ : ℝ) (v₀ v₁ v₂ : H) (t : ℝ) : H :=
  ODE.globalSolution (thirdOrderVectorField Ω F g h γ a₀ a₁ a₂)
    (lipschitzWith_thirdOrderVectorField Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂)
    (tripleMk v₀ v₁ v₂) (t - t₀) 0

section TrajectoryProps

variable [CompleteSpace H] {Ω : Set H} {F g : H → H} {h : H → EReal}
  (hφ : TauCeti.IsProper (constrainedCost Ω h))
  (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
  (hlsc : LowerSemicontinuous (constrainedCost Ω h))
  {η β : ℝ} (hF : ∀ x y : H, ‖F x - F y‖ ≤ η * ‖x - y‖)
  (hg : ∀ x y : H, ‖g x - g y‖ ≤ β * ‖x - y‖) {γ : ℝ} (hγ : 0 < γ)
include hφ hconv hlsc hF hg hγ

private noncomputable def strongGlobalTriple (a₀ a₁ a₂ t₀ : ℝ) (v₀ v₁ v₂ : H) (t : ℝ) :
    TripleSpace H :=
  ODE.globalSolution (thirdOrderVectorField Ω F g h γ a₀ a₁ a₂)
    (lipschitzWith_thirdOrderVectorField Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂)
    (tripleMk v₀ v₁ v₂) (t - t₀)

private lemma hasDerivAt_strongGlobalTriple (a₀ a₁ a₂ t₀ : ℝ) (v₀ v₁ v₂ : H) (t : ℝ) :
    HasDerivAt (strongGlobalTriple hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂)
      (thirdOrderVectorField Ω F g h γ a₀ a₁ a₂
        (strongGlobalTriple hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂ t)) t := by
  have hc := (ODE.hasDerivAt_globalSolution (thirdOrderVectorField Ω F g h γ a₀ a₁ a₂)
    (lipschitzWith_thirdOrderVectorField Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂)
    (tripleMk v₀ v₁ v₂) (t - t₀)).scomp t ((hasDerivAt_id t).sub_const t₀)
  convert hc using 1
  · rfl
  · simp [strongGlobalTriple]

private lemma iteratedDeriv_strongGlobalTrajectory (a₀ a₁ a₂ t₀ : ℝ) (v₀ v₁ v₂ : H) :
    let w := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
    let V := strongGlobalTriple hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
    iteratedDeriv 1 w = (fun t ↦ V t 1) ∧ iteratedDeriv 2 w = (fun t ↦ V t 2) ∧
      iteratedDeriv 3 w =
        (fun t ↦ -a₁ • V t 1 - a₂ • V t 2 - a₀ • gimviResidual Ω F g h γ (w t)) := by
  set V := strongGlobalTriple hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  set w := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  have hV := fun s ↦ hasDerivAt_tripleSpace_iff.mp
    (hasDerivAt_strongGlobalTriple hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂ s)
  have hw_eq : w = fun s ↦ V s 0 := rfl
  have h1 : iteratedDeriv 1 w = fun s ↦ V s 1 := by
    rw [iteratedDeriv_one, hw_eq]; exact funext fun s ↦ (hV s 0).deriv
  have h2 : iteratedDeriv 2 w = fun s ↦ V s 2 := by
    rw [iteratedDeriv_succ, h1]; exact funext fun s ↦ (hV s 1).deriv
  have h3 : iteratedDeriv 3 w = fun s ↦
      -a₁ • V s 1 - a₂ • V s 2 - a₀ • gimviResidual Ω F g h γ (w s) := by
    rw [iteratedDeriv_succ, h2]; exact funext fun s ↦ (hV s 2).deriv
  exact ⟨h1, h2, h3⟩

/-- The canonical global trajectory is of class `C^3` on all of `ℝ`. -/
theorem contDiff_three_strongGlobalTrajectory (a₀ a₁ a₂ t₀ : ℝ) (v₀ v₁ v₂ : H) :
    ContDiff ℝ 3 (strongGlobalTrajectory Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂) := by
  set w := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  have hV := fun t ↦ hasDerivAt_tripleSpace_iff.mp
    (hasDerivAt_strongGlobalTriple hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂ t)
  obtain ⟨hid1, hid2, hid3⟩ := iteratedDeriv_strongGlobalTrajectory
    hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  have hd0 : Differentiable ℝ (iteratedDeriv 0 w) := fun t ↦ (hV t 0).differentiableAt
  have hd1 : Differentiable ℝ (iteratedDeriv 1 w) := by
    rw [hid1]; exact fun t ↦ (hV t 1).differentiableAt
  have hd2 : Differentiable ℝ (iteratedDeriv 2 w) := by
    rw [hid2]; exact fun t ↦ (hV t 2).differentiableAt
  have hcont3 : Continuous (iteratedDeriv 3 w) := by
    have hEq3 : iteratedDeriv 3 w = fun t ↦
        (-a₁) • iteratedDeriv 1 w t - a₂ • iteratedDeriv 2 w t -
          a₀ • gimviResidual Ω F g h γ (iteratedDeriv 0 w t) := by
      ext t; rw [hid3, hid1, hid2]; dsimp only; rw [iteratedDeriv_zero, neg_smul]
    rw [hEq3]
    have hcΨ := (lipschitzWith_gimviResidual hφ hconv hlsc hF hg hγ).continuous
    exact ((continuous_const.smul hd1.continuous).sub (continuous_const.smul hd2.continuous)).sub
      (continuous_const.smul (hcΨ.comp hd0.continuous))
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · interval_cases m <;> [exact hd0.continuous; exact hd1.continuous;
      exact hd2.continuous; exact hcont3]
  · interval_cases m <;> [exact hd0; exact hd1; exact hd2]

/-- `strongGlobalTrajectory` is a strong global solution on `[t₀, +∞)`. -/
theorem isStrongGlobalSolution_strongGlobalTrajectory (a₀ a₁ a₂ t₀ : ℝ) (v₀ v₁ v₂ : H) :
    IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂
      (strongGlobalTrajectory Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂) := by
  set w := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  have hC3 := contDiff_three_strongGlobalTrajectory hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  obtain ⟨hid1, hid2, hid3⟩ := iteratedDeriv_strongGlobalTrajectory
    hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  have hidWithin : ∀ (j : ℕ), j ≤ 3 → ∀ t ∈ Set.Ici t₀,
      iteratedDerivWithin j w (Set.Ici t₀) t = iteratedDeriv j w t := fun j hj t ht ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici t₀)
      (hC3.contDiffAt.of_le (by norm_cast)) ht
  have hAC_le2 : ∀ (j : ℕ), j ≤ 2 → ∀ d₁ d₂ : ℝ,
      AbsolutelyContinuousOnInterval (iteratedDeriv j w) d₁ d₂ := fun j hj d₁ d₂ ↦ by
    have hdiff : Differentiable ℝ (iteratedDeriv j w) :=
      hC3.differentiable_iteratedDeriv j (by norm_cast; omega)
    have hcontd : Continuous (deriv (iteratedDeriv j w)) := by
      rw [← iteratedDeriv_succ]
      exact hC3.continuous_iteratedDeriv (j + 1) (by norm_cast; omega)
    exact (contDiff_one_iff_deriv.mpr ⟨hdiff, hcontd⟩).contDiffOn.absolutelyContinuousOnInterval
  refine ⟨fun j hj d₁ d₂ ht₀ hd ↦ ?_, fun j hj d₁ d₂ ht₀ hd ↦ ?_, .of_forall fun t ht ↦ ?_,
    ?_, ?_, ?_⟩
  · have hj2 : j ≤ 2 := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj; omega
    have hEq : Set.EqOn (iteratedDerivWithin j w (Set.Ici t₀)) (iteratedDeriv j w)
        (Set.Icc d₁ d₂) := fun t ht ↦ hidWithin j (by omega) t (ht₀.trans ht.1)
    have hderiv : ∀ t ∈ Set.Icc d₁ d₂, HasDerivWithinAt (iteratedDerivWithin j w (Set.Ici t₀))
        (iteratedDeriv (j + 1) w t) (Set.Icc d₁ d₂) t := fun t ht ↦ by
      have hd := (hC3.differentiable_iteratedDeriv j (by norm_cast; omega) t).hasDerivAt
      rw [← iteratedDeriv_succ] at hd
      exact hd.hasDerivWithinAt.congr hEq (hEq ht)
    exact isAbsContIntegralOn_of_hasDerivWithinAt hd hderiv
      (hC3.continuous_iteratedDeriv (j + 1) (by norm_cast; omega)).continuousOn
  · have hj3 : j ≤ 3 := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj; omega
    have hEq : Set.EqOn (iteratedDeriv j w) (iteratedDerivWithin j w (Set.Ici t₀)) (uIcc d₁ d₂) :=
      fun t ht ↦ (hidWithin j hj3 t (by rw [uIcc_of_le hd] at ht; exact ht₀.trans ht.1)).symm
    refine AbsolutelyContinuousOnInterval.congr ?_ hEq
    rcases Nat.le_or_eq_of_le_succ hj3 with hj2 | rfl
    · exact hAC_le2 j hj2 d₁ d₂
    · have hEq3 : iteratedDeriv 3 w = fun t ↦
          (-a₁) • iteratedDeriv 1 w t - a₂ • iteratedDeriv 2 w t -
            a₀ • gimviResidual Ω F g h γ (w t) := by
        ext t; rw [hid3, hid1, hid2]
      rw [hEq3]
      have hres_ac := (lipschitzWith_gimviResidual hφ hconv hlsc hF hg hγ)
        |>.comp_absolutelyContinuousOnInterval (hAC_le2 0 (by omega) d₁ d₂)
      exact (((hAC_le2 1 (by omega) d₁ d₂).const_smul (-a₁)).sub
        ((hAC_le2 2 (by omega) d₁ d₂).const_smul a₂)).sub (hres_ac.const_smul a₀)
  · rw [hidWithin 3 (by omega) t ht, hidWithin 2 (by omega) t ht, hidWithin 1 (by omega) t ht,
      hid3, hid2, hid1]
    module
  · simp [w, strongGlobalTrajectory]
  · rw [hidWithin 1 (by omega) t₀ (Set.mem_Ici.mpr le_rfl), hid1]; simp [strongGlobalTriple]
  · rw [hidWithin 2 (by omega) t₀ (Set.mem_Ici.mpr le_rfl), hid2]; simp [strongGlobalTriple]

/-- Uniqueness on `[t₀, +∞)`: any strong global solution coincides with `strongGlobalTrajectory`
on `Set.Ici t₀`. -/
theorem IsStrongGlobalSolution.eqOn_strongGlobalTrajectory {a₀ a₁ a₂ t₀ : ℝ} {v₀ v₁ v₂ : H}
    {w : ℝ → H} (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    Set.EqOn w (strongGlobalTrajectory Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂)
      (Set.Ici t₀) := by
  intro t ht
  set T := t + 1
  have hT : t₀ < T := by linarith [Set.mem_Ici.mp ht]
  set y : ℕ → ℝ → H := fun j ↦ iteratedDerivWithin j w (Set.Ici t₀)
  have h0 := (hw.1 0 (by simp) t₀ T le_rfl hT.le).eq_add_integral_derivWithin le_rfl hT
  have h1 := (hw.1 1 (by simp) t₀ T le_rfl hT.le).eq_add_integral_derivWithin le_rfl hT
  have h2 := (hw.1 2 (by simp) t₀ T le_rfl hT.le).eq_add_integral_derivWithin le_rfl hT
  have hc0 : ContinuousOn (y 0) (Set.Icc t₀ T) :=
    (hw.1 0 (by simp) t₀ T le_rfl hT.le).continuousOn hT.le
  have hc1 : ContinuousOn (y 1) (Set.Icc t₀ T) :=
    (hw.1 1 (by simp) t₀ T le_rfl hT.le).continuousOn hT.le
  have hc2 : ContinuousOn (y 2) (Set.Icc t₀ T) :=
    (hw.1 2 (by simp) t₀ T le_rfl hT.le).continuousOn hT.le
  set Y : ℝ → TripleSpace H := fun s ↦ tripleMk (y 0 s) (y 1 s) (y 2 s)
  set Φ := thirdOrderVectorField Ω F g h γ a₀ a₁ a₂
  have hY_cont : ContinuousOn Y (Set.Icc t₀ T) := by
    have hpi : ContinuousOn (fun s (i : Fin 3) ↦ Y s i) (Set.Icc t₀ T) :=
      continuousOn_pi.mpr fun i ↦ by fin_cases i <;> assumption
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ H)).symm.continuous.comp_continuousOn
      hpi).congr fun _ _ ↦ rfl
  have hΦY_cont : ContinuousOn (Φ ∘ Y) (Set.Icc t₀ T) :=
    (lipschitzWith_thirdOrderVectorField Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂).continuous
      |>.comp_continuousOn hY_cont
  have hY_int : ∀ r ∈ Set.Icc t₀ T, Y r = tripleMk v₀ v₁ v₂ + ∫ s in t₀..r, Φ (Y s) := by
    intro r hr
    have hint_Φ := (hΦY_cont.mono (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hr.1
    refine PiLp.ext fun i ↦ ?_
    let L : TripleSpace H →L[ℝ] H := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ H)
      i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ H)).toContinuousLinearMap
    have hL_int : (∫ s in t₀..r, Φ (Y s)) i = ∫ s in t₀..r, L (Φ (Y s)) :=
      (L.intervalIntegral_comp_comm hint_Φ).symm
    rw [PiLp.add_apply, hL_int]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_apply, ContinuousLinearMap.proj_apply]
    fin_cases i
    · have h0' := h0.2 r hr
      rw [show derivWithin (iteratedDerivWithin 0 w (Set.Ici t₀)) (Set.Ici t₀) = y 1 from
        (iteratedDerivWithin_succ).symm] at h0'
      change y 0 r = v₀ + ∫ s in t₀..r, y 1 s
      have hv0 : w t₀ = y 0 t₀ := by simp [y]
      rw [← hw.2.2.2.1, hv0]; exact h0'
    · have h1' := h1.2 r hr
      rw [show derivWithin (iteratedDerivWithin 1 w (Set.Ici t₀)) (Set.Ici t₀) = y 2 from
        (iteratedDerivWithin_succ).symm] at h1'
      change y 1 r = v₁ + ∫ s in t₀..r, y 2 s
      rw [← hw.2.2.2.2.1]; exact h1'
    · have h2' := h2.2 r hr
      rw [show derivWithin (iteratedDerivWithin 2 w (Set.Ici t₀)) (Set.Ici t₀) = y 3 from
        (iteratedDerivWithin_succ).symm] at h2'
      change y 2 r = v₂ +
          ∫ s in t₀..r, -a₁ • y 1 s - a₂ • y 2 s - a₀ • gimviResidual Ω F g h γ (y 0 s)
      dsimp only [y]
      rw [← hw.2.2.2.2.2, h2']; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hw.2.2.1] with s hs hs_mem
      rw [uIoc_of_le hr.1] at hs_mem
      have hode := hs hs_mem.1.le
      have hw0s : iteratedDerivWithin 0 w (Set.Ici t₀) s = w s := by simp
      rw [hw0s, ← sub_eq_zero]
      rw [show y 3 s - (-a₁ • iteratedDerivWithin 1 w (Set.Ici t₀) s -
          a₂ • iteratedDerivWithin 2 w (Set.Ici t₀) s - a₀ • gimviResidual Ω F g h γ (w s)) =
          iteratedDerivWithin 3 w (Set.Ici t₀) s + a₂ • iteratedDerivWithin 2 w (Set.Ici t₀) s +
          a₁ • iteratedDerivWithin 1 w (Set.Ici t₀) s + a₀ • gimviResidual Ω F g h γ (w s) by
        dsimp only [y]; module]
      exact hode
  have hY_deriv : ∀ r ∈ Set.Ico t₀ T, HasDerivWithinAt Y (Φ (Y r)) (Set.Ici r) r := by
    intro r hr
    have hint := (hΦY_cont.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hr.1
    have hmeas : StronglyMeasurableAtFilter (Φ ∘ Y) (𝓝[>] r) MeasureTheory.volume :=
      ⟨Set.Ioo r T, Ioo_mem_nhdsGT hr.2, (hΦY_cont.mono (Set.Ioo_subset_Icc_self.trans
        (Set.Icc_subset_Icc_left hr.1))).aestronglyMeasurable measurableSet_Ioo⟩
    have hcwa : ContinuousWithinAt (Φ ∘ Y) (Set.Ioi r) r :=
      (hΦY_cont r ⟨hr.1, hr.2.le⟩).mono_left <| nhdsWithin_le_iff.mpr <|
        Filter.mem_of_superset (Ioo_mem_nhdsGT hr.2) fun s hs ↦ ⟨hr.1.trans hs.1.le, hs.2.le⟩
    have hder := (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici r)
      hint hmeas hcwa).const_add (tripleMk v₀ v₁ v₂)
    refine hder.congr_of_eventuallyEq ?_ (hY_int r ⟨hr.1, hr.2.le⟩)
    filter_upwards [Ico_mem_nhdsGE hr.2] with s hs
    exact hY_int s ⟨hr.1.trans hs.1, hs.2.le⟩
  have hcont_V :
      ContinuousOn (strongGlobalTriple hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂)
        (Set.Icc t₀ T) :=
    (continuous_iff_continuousAt.mpr fun r ↦
      (hasDerivAt_strongGlobalTriple hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
        r).continuousAt).continuousOn
  have heq_V := ODE_solution_unique (fun _ ↦
    lipschitzWith_thirdOrderVectorField Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂)
    hY_cont hY_deriv hcont_V
    (fun r _ ↦ (hasDerivAt_strongGlobalTriple hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
      r).hasDerivWithinAt)
    (by
      have hy0 : y 0 t₀ = v₀ := hw.2.2.2.1
      have hy1 : y 1 t₀ = v₁ := hw.2.2.2.2.1
      have hy2 : y 2 t₀ = v₂ := hw.2.2.2.2.2
      simp only [Y, strongGlobalTriple, sub_self, ODE.globalSolution_zero, hy0, hy1, hy2])
  exact congrArg (fun p : TripleSpace H ↦ p 0) (heq_V ⟨ht, by linarith⟩)

/-- Smooth bootstrap for any strong global solution `w`: on `[t₀, +∞)`, `w` agrees with
`strongGlobalTrajectory`, is `C^3`, its derivatives up to order `3` match, the ODE holds
pointwise everywhere on `[t₀, +∞)`, and right/within derivatives hold everywhere on `[t₀, +∞)`. -/
theorem IsStrongGlobalSolution.bootstrap {a₀ a₁ a₂ t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    let wStar := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
    Set.EqOn w wStar (Set.Ici t₀) ∧ ContDiffOn ℝ 3 w (Set.Ici t₀) ∧
      (∀ j ≤ 3, Set.EqOn (iteratedDerivWithin j w (Set.Ici t₀)) (iteratedDeriv j wStar)
        (Set.Ici t₀)) ∧
      (∀ t ∈ Set.Ici t₀, iteratedDerivWithin 3 w (Set.Ici t₀) t +
        a₂ • iteratedDerivWithin 2 w (Set.Ici t₀) t +
        a₁ • iteratedDerivWithin 1 w (Set.Ici t₀) t + a₀ • gimviResidual Ω F g h γ (w t) = 0) ∧
      (∀ t ∈ Set.Ici t₀,
        HasDerivWithinAt w (iteratedDerivWithin 1 w (Set.Ici t₀) t) (Set.Ici t₀) t ∧
        HasDerivWithinAt (iteratedDerivWithin 1 w (Set.Ici t₀))
          (iteratedDerivWithin 2 w (Set.Ici t₀) t) (Set.Ici t₀) t ∧
        HasDerivWithinAt (iteratedDerivWithin 2 w (Set.Ici t₀))
          (iteratedDerivWithin 3 w (Set.Ici t₀) t) (Set.Ici t₀) t) := by
  intro wStar
  have hEq := hw.eqOn_strongGlobalTrajectory hφ hconv hlsc hF hg hγ
  have hC3 := contDiff_three_strongGlobalTrajectory hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  have hDerivEq : ∀ j ≤ 3,
      Set.EqOn (iteratedDerivWithin j w (Set.Ici t₀)) (iteratedDeriv j wStar) (Set.Ici t₀) :=
    fun j hj t ht ↦ by
      rw [iteratedDerivWithin_congr hEq ht]
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici t₀)
        (hC3.contDiffAt.of_le (by norm_cast)) ht
  obtain ⟨hid1, hid2, hid3⟩ := iteratedDeriv_strongGlobalTrajectory
    hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  refine ⟨hEq, hC3.contDiffOn.congr (fun t ht ↦ hEq ht), hDerivEq, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hDerivEq 3 (by omega) ht, hDerivEq 2 (by omega) ht, hDerivEq 1 (by omega) ht, hEq ht,
      hid3, hid2, hid1]
    module
  · refine ⟨?_, ?_, ?_⟩
    · have hd := (hC3.differentiable_iteratedDeriv 0 (by decide) t).hasDerivAt.hasDerivWithinAt
        (s := Set.Ici t₀)
      rw [iteratedDeriv_zero, ← iteratedDeriv_one] at hd
      simpa only [hDerivEq 1 (by omega) ht] using hd.congr hEq (hEq ht)
    · have hd := (hC3.differentiable_iteratedDeriv 1 (by decide) t).hasDerivAt.hasDerivWithinAt
        (s := Set.Ici t₀)
      rw [← iteratedDeriv_succ] at hd
      simpa only [hDerivEq 2 (by omega) ht] using
        hd.congr (hDerivEq 1 (by omega)) (hDerivEq 1 (by omega) ht)
    · have hd := (hC3.differentiable_iteratedDeriv 2 (by decide) t).hasDerivAt.hasDerivWithinAt
        (s := Set.Ici t₀)
      rw [← iteratedDeriv_succ] at hd
      simpa only [hDerivEq 3 (by omega) ht] using
        hd.congr (hDerivEq 2 (by omega)) (hDerivEq 2 (by omega) ht)

/-- Existence and uniqueness of strong global solutions on `[t₀, +∞)`:
there exists a unique curve `u : Set.Ici t₀ → H` whose extension by zero solves the third-order
IVP. -/
theorem existsUnique_strongGlobalSolution (a₀ a₁ a₂ t₀ : ℝ) (v₀ v₁ v₂ : H) :
    ∃! u : Set.Ici t₀ → H, IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂
      (fun t ↦ if ht : t₀ ≤ t then u ⟨t, ht⟩ else 0) := by
  set wStar := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  set uStar : Set.Ici t₀ → H := fun t ↦ wStar t.1
  have hwStar := isStrongGlobalSolution_strongGlobalTrajectory
    hφ hconv hlsc hF hg hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  have hEq_ext :
      Set.EqOn (fun t ↦ if ht : t₀ ≤ t then uStar ⟨t, ht⟩ else 0) wStar (Set.Ici t₀) :=
    fun t ht ↦ by simp only [Set.mem_Ici.mp ht, ↓reduceDIte, uStar]
  have hDeriv_ext : ∀ j, Set.EqOn
      (iteratedDerivWithin j (fun t ↦ if ht : t₀ ≤ t then uStar ⟨t, ht⟩ else 0) (Set.Ici t₀))
      (iteratedDerivWithin j wStar (Set.Ici t₀)) (Set.Ici t₀) :=
    fun j ↦ iteratedDerivWithin_congr hEq_ext
  refine ⟨uStar, ⟨fun j hj d₁ d₂ ht₀ hd ↦ ?_, fun j hj d₁ d₂ ht₀ hd ↦ ?_, ?_, ?_, ?_, ?_⟩,
    fun u hu ↦ ?_⟩
  · obtain ⟨z, hz, hrep⟩ := hwStar.1 j hj d₁ d₂ ht₀ hd
    refine ⟨z, hz, fun t ht ↦ ?_⟩
    rw [hDeriv_ext j (ht₀.trans ht.1), hDeriv_ext j ht₀, hrep t ht]
  · refine (hwStar.2.1 j hj d₁ d₂ ht₀ hd).congr fun t ht ↦ ?_
    rw [uIcc_of_le hd] at ht; exact (hDeriv_ext j (ht₀.trans ht.1)).symm
  · filter_upwards [hwStar.2.2.1] with t ht_ode ht
    have hval : (if ht' : t₀ ≤ t then uStar ⟨t, ht'⟩ else 0) = wStar t := hEq_ext ht
    rw [hDeriv_ext 3 ht, hDeriv_ext 2 ht, hDeriv_ext 1 ht, hval]
    exact ht_ode ht
  · exact (hEq_ext (Set.mem_Ici.mpr le_rfl)).trans hwStar.2.2.2.1
  · rw [hDeriv_ext 1 (Set.mem_Ici.mpr le_rfl), hwStar.2.2.2.2.1]
  · rw [hDeriv_ext 2 (Set.mem_Ici.mpr le_rfl), hwStar.2.2.2.2.2]
  · ext ⟨t, ht⟩
    have hEq_u := hu.eqOn_strongGlobalTrajectory hφ hconv hlsc hF hg hγ (Set.mem_Ici.mpr ht)
    split_ifs at hEq_u with h
    · exact hEq_u
    · exact absurd ht h

end TrajectoryProps

end ThirdOrderODE

/-! ### Forward Difference Operators and Discrete Schemes -/

section DiscreteDifferences

/-- Iterated forward difference `w^{\Delta^{(p)}}` of order `p`. -/
def fwdDiff {ι α : Type*} [Add ι] [One ι] [AddCommGroup α] : ℕ → (ι → α) → ι → α
  | 0, w => w
  | p + 1, w => fun k ↦ fwdDiff p w (k + 1) - fwdDiff p w k

/-- Zeroth forward difference is the sequence itself. -/
@[simp] theorem fwdDiff_zero {ι α : Type*} [Add ι] [One ι] [AddCommGroup α] (w : ι → α) :
    fwdDiff 0 w = w := rfl

/-- Step recurrence for `fwdDiff`. -/
theorem fwdDiff_succ {ι α : Type*} [Add ι] [One ι] [AddCommGroup α] (p : ℕ) (w : ι → α) (k : ι) :
    fwdDiff (p + 1) w k = fwdDiff p w (k + 1) - fwdDiff p w k := rfl

/-- First forward difference `w^\Delta(k) = w(k + 1) - w(k)`. -/
@[simp] theorem fwdDiff_one_apply {ι α : Type*} [Add ι] [One ι] [AddCommGroup α]
    (w : ι → α) (k : ι) : fwdDiff 1 w k = w (k + 1) - w k := rfl

/-- `fwdDiff (p + 1) w = fwdDiff 1 (fwdDiff p w)`. -/
theorem fwdDiff_succ_eq_fwdDiff_one {ι α : Type*} [Add ι] [One ι] [AddCommGroup α]
    (p : ℕ) (w : ι → α) : fwdDiff (p + 1) w = fwdDiff 1 (fwdDiff p w) := rfl

/-- Commutativity `fwdDiff (p + 1) w = fwdDiff p (fwdDiff 1 w)`. -/
theorem fwdDiff_succ' {ι α : Type*} [Add ι] [One ι] [AddCommGroup α] (p : ℕ) (w : ι → α) :
    fwdDiff (p + 1) w = fwdDiff p (fwdDiff 1 w) := by
  induction p with
  | zero => rfl
  | succ p ih => ext k; rw [fwdDiff_succ, ih, fwdDiff_succ]

/-- Second forward difference expansion on `[AddCommMonoidWithOne ι]` (covering `ℕ` and `ℤ`). -/
theorem fwdDiff_two_apply {ι α : Type*} [AddCommMonoidWithOne ι] [AddCommGroup α]
    (w : ι → α) (k : ι) :
    fwdDiff 2 w k = w (k + 2) - (2 : ℕ) • w (k + 1) + w k := by
  have hk2 : k + 1 + 1 = k + 2 := by rw [add_assoc, one_add_one_eq_two]
  rw [fwdDiff_succ, fwdDiff_one_apply, fwdDiff_one_apply, hk2, two_nsmul]
  abel

/-- Third forward difference expansion on `[AddCommMonoidWithOne ι]` (covering `ℕ` and `ℤ`). -/
theorem fwdDiff_three_apply {ι α : Type*} [AddCommMonoidWithOne ι] [AddCommGroup α]
    (w : ι → α) (k : ι) :
    fwdDiff 3 w k = w (k + 3) - (3 : ℕ) • w (k + 2) + (3 : ℕ) • w (k + 1) - w k := by
  have hk2 : k + 1 + 1 = k + 2 := by rw [add_assoc, one_add_one_eq_two]
  have hk3 : k + 1 + 2 = k + 3 := by
    rw [add_assoc, show (1 : ι) + 2 = 3 by rw [add_comm, two_add_one_eq_three]]
  have h3a : (3 : ℕ) • w (k + 2) = w (k + 2) + w (k + 2) + w (k + 2) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]
  have h3b : (3 : ℕ) • w (k + 1) = w (k + 1) + w (k + 1) + w (k + 1) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]
  rw [fwdDiff_succ, fwdDiff_two_apply, fwdDiff_two_apply, hk2, hk3, two_nsmul, h3a, h3b]
  abel

/-- Telescoping sum of `fwdDiff 1 f` over `Finset.range n`. -/
theorem sum_range_fwdDiff_one {α : Type*} [AddCommGroup α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range n, fwdDiff 1 f k = f n - f 0 := by
  simpa only [fwdDiff_one_apply] using Finset.sum_range_sub f n

/-- Telescoping sum of `fwdDiff 1 f` over `Finset.Ico a b` (`a ≤ b`). -/
theorem sum_Ico_fwdDiff_one {α : Type*} [AddCommGroup α] (f : ℕ → α) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, fwdDiff 1 f k = f b - f a := by
  simpa only [fwdDiff_one_apply] using Finset.sum_Ico_sub f hab

section DifferenceRules

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Discrete product rule for inner products. -/
theorem fwdDiff_one_inner {ι : Type*} [Add ι] [One ι] (y z : ι → H) (k : ι) :
    fwdDiff 1 (fun j ↦ ⟪y j, z j⟫_ℝ) k =
      ⟪fwdDiff 1 y k, fwdDiff 1 z k⟫_ℝ + ⟪fwdDiff 1 y k, z k⟫_ℝ + ⟪y k, fwdDiff 1 z k⟫_ℝ := by
  simp only [fwdDiff_one_apply, inner_sub_left, inner_sub_right]; ring

/-- Exponential/geometric shift identity for `ℕ`-indexed sequences. -/
theorem pow_succ_smul_fwdDiff_one (θ : ℝ) (z : ℕ → H) (k : ℕ) :
    θ ^ (k + 1) • fwdDiff 1 z k =
      fwdDiff 1 (fun j ↦ θ ^ j • z j) k + ((1 - θ) * θ ^ k) • z k := by
  simp only [fwdDiff_one_apply, pow_succ', mul_smul, smul_sub, sub_smul, one_smul]; abel

/-- Real scalar version of the geometric shift identity for `ℕ`-indexed sequences. -/
theorem pow_succ_mul_fwdDiff_one (θ : ℝ) (z : ℕ → ℝ) (k : ℕ) :
    θ ^ (k + 1) * fwdDiff 1 z k =
      fwdDiff 1 (fun j ↦ θ ^ j * z j) k + (1 - θ) * θ ^ k * z k := by
  simp only [fwdDiff_one_apply, pow_succ']; ring

/-- Geometric shift identity for `ℤ`-indexed sequences (`θ ≠ 0`). -/
theorem zpow_add_one_smul_fwdDiff_one {θ : ℝ} (hθ : θ ≠ 0) (z : ℤ → H) (k : ℤ) :
    θ ^ (k + 1) • fwdDiff 1 z k =
      fwdDiff 1 (fun j ↦ θ ^ j • z j) k + ((1 - θ) * θ ^ k) • z k := by
  simp only [fwdDiff_one_apply, zpow_add_one₀ hθ, mul_comm (θ ^ k) θ, mul_smul, smul_sub,
    sub_smul, one_smul]; abel

/-- Discrete norm-square difference identity. -/
theorem fwdDiff_one_norm_sq {ι : Type*} [Add ι] [One ι] (x : ι → H) (k : ι) :
    fwdDiff 1 (fun j ↦ ‖x j‖ ^ 2) k =
      ‖fwdDiff 1 x k‖ ^ 2 + 2 * ⟪fwdDiff 1 x k, x k⟫_ℝ := by
  have h := fwdDiff_one_inner x x k
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h, real_inner_comm (x k) (fwdDiff 1 x k)]; ring

/-- Discrete third-order GIMVI solution predicate on `ι → H` (`ℕ → H` or `ℤ → H`). -/
def IsDiscreteThirdOrderSol {ι : Type*} [AddCommMonoidWithOne ι] (Ω : Set H) (F g : H → H)
    (h : H → EReal) (γ a₀ a₁ a₂ : ℝ) (w : ι → H) : Prop :=
  ∀ k : ι, fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k +
    a₀ • gimviResidual Ω F g h γ (w k) = 0

/-- Definitional equality for `IsDiscreteThirdOrderSol`. -/
theorem isDiscreteThirdOrderSol_def {ι : Type*} [AddCommMonoidWithOne ι] (Ω : Set H) (F g : H → H)
    (h : H → EReal) (γ a₀ a₁ a₂ : ℝ) (w : ι → H) :
    IsDiscreteThirdOrderSol Ω F g h γ a₀ a₁ a₂ w =
      (∀ k : ι, fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k +
        a₀ • gimviResidual Ω F g h γ (w k) = 0) := rfl

/-- Logical equivalence unfolding `IsDiscreteThirdOrderSol`. -/
@[simp, grind =] theorem isDiscreteThirdOrderSol_iff {ι : Type*} [AddCommMonoidWithOne ι]
    {Ω : Set H} {F g : H → H} {h : H → EReal} {γ a₀ a₁ a₂ : ℝ} {w : ι → H} :
    IsDiscreteThirdOrderSol Ω F g h γ a₀ a₁ a₂ w ↔
      ∀ k : ι, fwdDiff 3 w k + a₂ • fwdDiff 2 w k + a₁ • fwdDiff 1 w k +
        a₀ • gimviResidual Ω F g h γ (w k) = 0 := Iff.rfl

/-- Explicit recurrence characterization of discrete third-order GIMVI trajectories. -/
theorem isDiscreteThirdOrderSol_iff_recurrence {ι : Type*} [AddCommMonoidWithOne ι]
    {Ω : Set H} {F g : H → H} {h : H → EReal} {γ a₀ a₁ a₂ : ℝ} {w : ι → H} :
    IsDiscreteThirdOrderSol Ω F g h γ a₀ a₁ a₂ w ↔
      ∀ k : ι, w (k + 3) = (3 - a₂) • w (k + 2) + (2 * a₂ - a₁ - 3) • w (k + 1) +
        (a₁ + 1 - a₂) • w k - a₀ • gimviResidual Ω F g h γ (w k) := by
  refine forall_congr' fun k ↦ ?_
  rw [fwdDiff_three_apply, fwdDiff_two_apply, fwdDiff_one_apply]
  have hns3a : (3 : ℕ) • w (k + 2) = (3 : ℝ) • w (k + 2) := by norm_cast
  have hns3b : (3 : ℕ) • w (k + 1) = (3 : ℝ) • w (k + 1) := by norm_cast
  have hns2 : (2 : ℕ) • w (k + 1) = (2 : ℝ) • w (k + 1) := by norm_cast
  rw [hns3a, hns3b, hns2]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hlin : w (k + 3) = w (k + 3) - (w (k + 3) - (3 : ℝ) • w (k + 2) +
        (3 : ℝ) • w (k + 1) - w k + a₂ • (w (k + 2) - (2 : ℝ) • w (k + 1) + w k) +
        a₁ • (w (k + 1) - w k) + a₀ • gimviResidual Ω F g h γ (w k)) := by rw [heq, sub_zero]
    rw [hlin]; module
  · rw [heq]; module

/-- Double-momentum reformulation of discrete third-order GIMVI trajectories. -/
theorem isDiscreteThirdOrderSol_iff_doubleMomentum {ι : Type*} [AddCommMonoidWithOne ι]
    {Ω : Set H} {F g : H → H} {h : H → EReal} {γ a₀ a₁ a₂ : ℝ} {w : ι → H} :
    IsDiscreteThirdOrderSol Ω F g h γ a₀ a₁ a₂ w ↔
      ∀ k : ι, w (k + 3) = w (k + 2) + (2 - a₂) • (w (k + 2) - w (k + 1)) +
        (a₂ - a₁ - 1) • (w (k + 1) - w k) - a₀ • gimviResidual Ω F g h γ (w k) := by
  rw [isDiscreteThirdOrderSol_iff_recurrence]
  refine forall_congr' fun k ↦ ?_
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩ <;> [rw [h1]; rw [h2]] <;> module

/-- Explicit discrete trajectory generated recursively from `(w₀, w₁, w₂)` on `ℕ`. -/
noncomputable def discreteTrajectory (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (w₀ w₁ w₂ : H) : ℕ → H
  | 0 => w₀
  | 1 => w₁
  | 2 => w₂
  | k + 3 =>
    (3 - a₂) • discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ (k + 2) +
      (2 * a₂ - a₁ - 3) • discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ (k + 1) +
      (a₁ + 1 - a₂) • discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ k -
      a₀ • gimviResidual Ω F g h γ (discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ k)

@[simp] theorem discreteTrajectory_zero (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (w₀ w₁ w₂ : H) :
    discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ 0 = w₀ := rfl

@[simp] theorem discreteTrajectory_one (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (w₀ w₁ w₂ : H) :
    discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ 1 = w₁ := rfl

@[simp] theorem discreteTrajectory_two (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (w₀ w₁ w₂ : H) :
    discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ 2 = w₂ := rfl

theorem discreteTrajectory_add_three (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (w₀ w₁ w₂ : H) (k : ℕ) :
    discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ (k + 3) =
      (3 - a₂) • discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ (k + 2) +
        (2 * a₂ - a₁ - 3) • discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ (k + 1) +
        (a₁ + 1 - a₂) • discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ k -
        a₀ • gimviResidual Ω F g h γ (discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂ k) := rfl

/-- `discreteTrajectory` satisfies `IsDiscreteThirdOrderSol`. -/
theorem isDiscreteThirdOrderSol_discreteTrajectory (Ω : Set H) (F g : H → H) (h : H → EReal)
    (γ a₀ a₁ a₂ : ℝ) (w₀ w₁ w₂ : H) :
    IsDiscreteThirdOrderSol Ω F g h γ a₀ a₁ a₂
      (discreteTrajectory Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂) :=
  isDiscreteThirdOrderSol_iff_recurrence.mpr
    (discreteTrajectory_add_three Ω F g h γ a₀ a₁ a₂ w₀ w₁ w₂)

/-- Uniqueness of `ℕ`-indexed discrete third-order trajectories from `(w₀, w₁, w₂)`. -/
theorem discreteTrajectory_eq_of_isDiscreteThirdOrderSol {Ω : Set H} {F g : H → H} {h : H → EReal}
    {γ a₀ a₁ a₂ : ℝ} {w : ℕ → H} (hw : IsDiscreteThirdOrderSol Ω F g h γ a₀ a₁ a₂ w) (k : ℕ) :
    w k = discreteTrajectory Ω F g h γ a₀ a₁ a₂ (w 0) (w 1) (w 2) k := by
  have hrec := isDiscreteThirdOrderSol_iff_recurrence.mp hw
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | m + 3 =>
      rw [hrec m, discreteTrajectory_add_three,
        ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]

end DifferenceRules

end DiscreteDifferences

end Papers.arxiv_2602_11817
