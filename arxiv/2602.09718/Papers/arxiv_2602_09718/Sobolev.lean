module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "SAQNN: Spectral Adaptive Quantum Neural Network as a Universal Approximator",
   arXiv:2602.09718, https://arxiv.org/abs/2602.09718. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09718.Approximation
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobolev Spaces, Approximation Numbers, and Counterexamples (`arXiv:2602.09718`)

This module formalizes the definition of approximation numbers (`main.tex:1133-1138`), the
non-periodic Sobolev space `H^s((-\pi, \pi))` (`main.tex:806-819`) via `TauCeti.Wkp`, the periodic
Sobolev Hilbert spaces `PeriodicSobolev d s` (on `[-\pi, \pi]^d`) and `UnitTorusSobolev d s`
(on `[0, 1]^d`), the exact diagonal characterization of their `L^2` Sobolev embedding approximation
numbers, and two public counterexample theorems documenting Case-1 discrepancies in Lemma
`lem:error` (`main.tex:1141-1152`).

## Main definitions

* `approxNumber`: the `n`-th approximation number `a_n(T)` (`ContinuousLinearMap.singularValue`).
* `cubePiOpen1`: the open interval `(-\pi, \pi) ⊆ ℝ` for `TauCeti.Wkp`.
* `freqNormSq`, `sobolevWeight`, `unitTorusWeight`: Euclidean squared frequency norm and Sobolev
  weights `(1 + ‖j‖_2^2)^{s/2}` and `(1 + (2π)^2 ‖j‖_2^2)^{s/2}`.
* `WeightedTorusSobolev`, `PeriodicSobolev`, `UnitTorusSobolev`: periodic Sobolev Hilbert spaces
  on `𝕋^d` modeled isometrically via weighted `ℓ²(ℤ^d, ℂ)` Fourier coefficients.
* `freqEnum`, `cumCard`: non-decreasing enumeration of `ℤ^d` by `freqNormSq` and lattice ball
  counts `|{j ∈ ℤ^d : ‖j‖_2^2 < R}|`.
* `periodicSobolevEmbedding`, `unitTorusSobolevEmbedding`: compact Sobolev embeddings into
  `L²(UnitAddTorus (Fin d))`.
* `periodicSobolevFourierProj`: optimal rank-`≤ n` Fourier projection achieving `a_n`.

## Main results

* `approxNumber_def`: exact infimum characterization `a_n(T) = ⨅_{rank R ≤ n} ‖T - R‖₊`.
* `counterexample_lem_error_nonperiodic`: Case-1 counterexample (`d = 1, s = 2, n = 21`,
  `f(x) = x`) proving that Lemma `lem:error` fails on the non-periodic Sobolev space
  `H^2((-\pi, \pi))` (`main.tex:806-819, 1141-1152`).
* `approxNumber_periodicSobolevEmbedding_eq`, `approxNumber_unitTorusSobolevEmbedding_eq`:
  exact values of `a_n` for the periodic and unit-torus Sobolev embeddings, attained by
  `periodicSobolevFourierProj` (`main.tex:1151`).
* `approxNumber_periodicSobolev_le_of_cumCard_le`,
  `le_approxNumber_periodicSobolev_of_lt_cumCard`: exact lattice-count upper and lower bounds.
* `counterexample_lem_error_const_four`: Case-1 counterexample (`d = 113, n = 2^{113}`, any `s > 0`)
  proving that the constant `4^s` in Branch 2 of Lemma `lem:error` (`main.tex:1148`) fails on the
  `[-\pi, \pi]^d` periodic norm `(1 + ‖j‖_2^2)^{s/2}` (repaired to `6^s` on `[-\pi, \pi]^d` and
  `4^s` verbatim on `[0, 1]^d` in `SobolevBounds.lean`).
-/

public section

namespace Papers.arxiv_2602_09718

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

/-! ### Approximation Numbers (`main.tex:1133-1138`) -/

/-- The `n`-th approximation number `a_n(T)` of a bounded linear operator `T : E →L[𝕜] F`
(`main.tex:1133-1138`), reusing `TauCeti`'s `ContinuousLinearMap.singularValue`. -/
noncomputable abbrev approxNumber {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) : ℝ≥0 :=
  T.singularValue n

/-- Exact definition `a_n(T) = ⨅ {R : E →L[𝕜] F // R.rank ≤ n}, ‖T - R‖₊`
(`main.tex:1136`). -/
theorem approxNumber_def {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) :
    approxNumber T n = ⨅ R : {R : E →L[𝕜] F // R.rank ≤ n}, ‖T - R.1‖₊ :=
  ContinuousLinearMap.singularValue_def T n

/-! ### Counterexample A: Non-Periodic `H^2((-\pi, \pi))` vs. Lemma `lem:error` -/

/-- The open interval `(-\pi, \pi) ⊆ ℝ` as a `TopologicalSpace.Opens ℝ` for `TauCeti.Wkp`. -/
noncomputable def cubePiOpen1 : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (-Real.pi) Real.pi, isOpen_Ioo⟩

private lemma integral_exp_int_mul_pi (m : ℤ) (hm : m ≠ 0) :
    ∫ x in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) = 0 := by
  have hm0 : Complex.I * (m : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
  let F : ℝ → ℂ := fun x ↦ (Complex.I * (m : ℂ))⁻¹ * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (m : ℂ))
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
        (Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) * (Complex.I * (m : ℂ))) x :=
      h1.cexp
    have h3 := h2.const_mul (Complex.I * (m : ℂ))⁻¹
    convert h3 using 1
    field_simp [hm0]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))
      volume (-Real.pi) Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp_eq : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
    have h1 : Complex.I * (m : ℂ) * (Real.pi : ℂ) = (m : ℂ) * (Real.pi * Complex.I) := by ring
    have h2 : Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) =
        ((-m : ℤ) : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
    rw [h1, h2, Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  simp [F, hexp_eq]

private lemma integral_x_mul_exp_neg11 :
    ∫ x in (-Real.pi)..Real.pi, (x : ℂ) * Complex.exp (-11 * Complex.I * (x : ℂ)) =
      -((2 * Real.pi / 11 : ℝ) : ℂ) * Complex.I := by
  let F : ℝ → ℂ := fun x ↦
    ((Complex.I * (x : ℂ)) / 11 + (1 : ℂ) / 121) * Complex.exp (-11 * Complex.I * (x : ℂ))
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt F ((x : ℂ) * Complex.exp (-11 * Complex.I * (x : ℂ))) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ (Complex.I * (t : ℂ)) / 11 + (1 : ℂ) / 121)
        (Complex.I / 11) x := by
      have h1 := ((hx.const_mul Complex.I).div_const (11 : ℂ)).add_const ((1 : ℂ) / 121)
      simpa using h1
    have harg : HasDerivAt (fun t : ℝ ↦ -11 * Complex.I * (t : ℂ)) (-11 * Complex.I) x := by
      simpa using hx.const_mul (-11 * Complex.I)
    have hexp := harg.cexp
    have hprod := hlin.mul hexp
    convert hprod using 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hI2]
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-11 * Complex.I * (x : ℂ)))
      volume (-Real.pi) Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hp : Complex.exp (-11 * Complex.I * (Real.pi : ℂ)) = -1 := by
    have h1 : -11 * Complex.I * (Real.pi : ℂ) = ((-11 : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    norm_num
  have hm : Complex.exp (-11 * Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    have h1 : -11 * Complex.I * ((-Real.pi : ℝ) : ℂ) = ((11 : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    norm_num
  simp only [F]
  rw [hp, hm]
  push_cast
  ring

private lemma sq_integral_le_cauchy_Ioo {g : ℝ → ℝ}
    (hg1 : IntegrableOn g (Set.Ioo (-Real.pi) Real.pi) volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) (Set.Ioo (-Real.pi) Real.pi) volume) :
    (∫ x in Set.Ioo (-Real.pi) Real.pi, g x) ^ 2 ≤
      (2 * Real.pi) * ∫ x in Set.Ioo (-Real.pi) Real.pi, g x ^ 2 := by
  let S : Set ℝ := Set.Ioo (-Real.pi) Real.pi
  let μS : Measure ℝ := volume.restrict S
  have hfin : IsFiniteMeasure μS := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hvol : μS.real Set.univ = 2 * Real.pi := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let c : ℝ := (∫ x in S, g x) / (2 * Real.pi)
  have hconst_int : Integrable (fun _ : ℝ ↦ c ^ 2) μS := integrable_const (c ^ 2)
  have hlin_int : Integrable (fun x : ℝ ↦ (2 * c) * g x) μS := hg1.const_mul (2 * c)
  have hsub_int : Integrable (fun x : ℝ ↦ g x ^ 2 - (2 * c) * g x) μS := hg2.sub hlin_int
  have hnonneg : 0 ≤ ∫ x in S, (g x - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun x _ ↦ sq_nonneg (g x - c)
  have hexpand : (fun x : ℝ ↦ (g x - c) ^ 2) =
      fun x ↦ (g x ^ 2 - (2 * c) * g x) + c ^ 2 := by
    funext x; ring
  have hcalc : ∫ x in S, (g x - c) ^ 2 =
      (∫ x in S, g x ^ 2) - (2 * c) * (∫ x in S, g x) + (2 * Real.pi) * c ^ 2 := by
    rw [hexpand]
    change ∫ x, ((g x ^ 2 - (2 * c) * g x) + c ^ 2) ∂μS = _
    rw [integral_add hsub_int hconst_int, integral_sub hg2 hlin_int,
      integral_const_mul, integral_const, smul_eq_mul, hvol]
  rw [hcalc] at hnonneg
  have hsimp : (2 * c) * (∫ x in S, g x) - (2 * Real.pi) * c ^ 2 =
      (∫ x in S, g x) ^ 2 / (2 * Real.pi) := by
    dsimp only [c]
    field_simp [h2pi_pos.ne']
    ring
  have hdiv : (∫ x in S, g x) ^ 2 / (2 * Real.pi) ≤ ∫ x in S, g x ^ 2 := by linarith
  have hmul := (div_le_iff₀ h2pi_pos).mp hdiv
  linarith

/-- **Counterexample A (`main.tex:806-819, 1141-1152`)**:
On the non-periodic Sobolev space `H^2((-\pi, \pi))` (`TauCeti.Wkp volume cubePiOpen1 2 2`),
there exists a unit-ball element `u` (`‖u‖ ≤ 1`, obtained by normalizing `f(x) = x`) whose
`L^2((-\pi, \pi))` approximation error by **every** `21`-term trigonometric polynomial
`∑_{k=-10}^{10} a_k e^{ikx}` strictly exceeds the Lemma `lem:error` bound
`4^2 · 1^{-1} · 21^{-2} = 16 / 441` (`d = 1, s = 2, n = 21 ≥ 2^1`). -/
theorem counterexample_lem_error_nonperiodic :
    ∃ u : TauCeti.Wkp (volume : Measure ℝ) cubePiOpen1 2 2,
      ‖u‖ ≤ 1 ∧
      ∀ a : ℤ → ℂ,
        (4 : ℝ) ^ (2 : ℝ) * (1 : ℝ) ^ (-(2 : ℝ) / 2) * (21 : ℝ) ^ (-(2 : ℝ) / 1) <
          (eLpNorm (fun x : ℝ ↦
              (TauCeti.Wkp.value 2 u x : ℂ) -
                ∑ k ∈ Finset.Icc (-10 : ℤ) 10,
                  a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
            2 (volume.restrict (cubePiOpen1 : Set ℝ))).toReal := by
  have hbdd : Bornology.IsBounded (cubePiOpen1 : Set ℝ) := Metric.isBounded_Ioo _ _
  rcases TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
      (mu := (volume : Measure ℝ)) (Omega := cubePiOpen1) (p := 2) hbdd
      (ContinuousLinearMap.id ℝ ℝ) with ⟨v, hv_val, hv_grad⟩
  have hdual1 : (InnerProductSpace.toDual ℝ ℝ).symm (ContinuousLinearMap.id ℝ ℝ) = (1 : ℝ) := by
    apply (InnerProductSpace.toDual ℝ ℝ).injective
    ext
    simp
  have hv_grad1 : TauCeti.W1p.gradient v =ᵐ[volume.restrict (cubePiOpen1 : Set ℝ)]
      fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [hv_grad] with x hx
    simpa [hdual1] using hx
  let v1 : TauCeti.Wkp (volume : Measure ℝ) cubePiOpen1 2 1 := v
  have hv1_grad : TauCeti.Wkp.iteratedGradient 0 v1 = TauCeti.W1p.gradient v :=
    TauCeti.Wkp.iteratedGradient_zero v1
  have hweak0 : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) cubePiOpen1
      (TauCeti.Wkp.iteratedGradient 0 v1)
      (0 : Lp (TauCeti.IteratedGradient ℝ 1) 2 (volume.restrict (cubePiOpen1 : Set ℝ))) := by
    have hconst : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) cubePiOpen1
        (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) :=
      TauCeti.hasWeakFDerivOn_iff.mpr fun w ↦ TauCeti.hasWeakLineDerivOn_const (1 : ℝ)
    have h1 : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) cubePiOpen1
        (TauCeti.Wkp.iteratedGradient 0 v1) (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) := by
      rw [hv1_grad]
      exact hconst.congr_ae hv_grad1.symm
    exact h1.congr_ae_deriv
      (Lp.coeFn_zero (TauCeti.IteratedGradient ℝ 1) 2 (volume.restrict (cubePiOpen1 : Set ℝ))).symm
  let u0 : TauCeti.Wkp (volume : Measure ℝ) cubePiOpen1 2 2 :=
    TauCeti.Wkp.mk 0 v1 0 hweak0
  have hu0_val : TauCeti.Wkp.value 2 u0 =ᵐ[volume.restrict (cubePiOpen1 : Set ℝ)]
      fun x : ℝ ↦ x := by
    have hmk : TauCeti.Wkp.value 2 u0 = TauCeti.Wkp.value 1 v1 :=
      TauCeti.Wkp.value_mk 0 v1 0 hweak0
    rw [hmk, TauCeti.Wkp.value_one]
    exact hv_val
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hval_sq : ‖TauCeti.W1p.value v‖ ^ 2 = 2 * Real.pi ^ 3 / 3 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq v]
    have hcongr : ∫ x in (cubePiOpen1 : Set ℝ), (TauCeti.W1p.value v x) ^ 2 =
        ∫ x in Set.Ioo (-Real.pi) Real.pi, x ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hv_val] with x hx
      simp [hx]
    have hpow_int : ∫ x in (-Real.pi)..Real.pi, x ^ 2 = 2 * Real.pi ^ 3 / 3 := by
      have hd : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun t : ℝ ↦ t * t * t / 3) (x ^ 2) x := fun x _ ↦ by
        have h := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).mul (hasDerivAt_id' x)).div_const 3
        convert h using 1
        simp only [Pi.mul_apply]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi_le, hpow_int]
  have hgrad_sq : ‖TauCeti.W1p.gradient v‖ ^ 2 = 2 * Real.pi := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v]
    have hcongr : ∫ x in (cubePiOpen1 : Set ℝ), ‖TauCeti.W1p.gradient v x‖ ^ 2 =
        ∫ _x in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hv_grad1] with x hx
      simp [hx]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hu0_norm_sq : ‖u0‖ ^ 2 = 2 * Real.pi ^ 3 / 3 + 2 * Real.pi := by
    rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u0]
    have hlo : TauCeti.Wkp.lowerOrder 1 u0 = v1 := TauCeti.Wkp.lowerOrder_mk 0 v1 0 hweak0
    have hig : TauCeti.Wkp.iteratedGradient 1 u0 = 0 :=
      TauCeti.Wkp.iteratedGradient_mk 0 v1 0 hweak0
    have hv1_norm : ‖v1‖ = ‖v‖ := rfl
    rw [hlo, hig, norm_zero, zero_pow two_ne_zero, add_zero, hv1_norm,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v, hval_sq, hgrad_sq]
  have hu0_pos : 0 < ‖u0‖ := by
    by_contra h0
    have hzero : ‖u0‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg u0)
    have hsq0 : ‖u0‖ ^ 2 = 0 := by rw [hzero]; norm_num
    rw [hu0_norm_sq] at hsq0
    have hpos : 0 < 2 * Real.pi ^ 3 / 3 + 2 * Real.pi := by positivity
    linarith
  have hu0_sq_lt : ‖u0‖ ^ 2 < 10 * Real.pi := by
    rw [hu0_norm_sq]
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    nlinarith [sq_nonneg Real.pi]
  let u : TauCeti.Wkp (volume : Measure ℝ) cubePiOpen1 2 2 := (‖u0‖⁻¹) • u0
  refine ⟨u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0_pos.le), inv_mul_cancel₀ hu0_pos.ne']
  · intro a
    let P : ℝ → ℂ := fun x ↦
      ∑ k ∈ Finset.Icc (-10 : ℤ) 10, a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
    let hdiff : ℝ → ℂ := fun x ↦ ((‖u0‖⁻¹ * x : ℝ) : ℂ) - P x
    have hu_val : TauCeti.Wkp.value 2 u =ᵐ[volume.restrict (cubePiOpen1 : Set ℝ)]
        fun x : ℝ ↦ ‖u0‖⁻¹ * x := by
      rw [TauCeti.Wkp.value_smul]
      filter_upwards [Lp.coeFn_smul (‖u0‖⁻¹) (TauCeti.Wkp.value 2 u0), hu0_val] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have hdiff_ae : (fun x : ℝ ↦ (TauCeti.Wkp.value 2 u x : ℂ) - P x) =ᵐ[
        volume.restrict (cubePiOpen1 : Set ℝ)] hdiff := by
      filter_upwards [hu_val] with x hx
      simp [hdiff, hx]
    rw [eLpNorm_congr_ae hdiff_ae]
    have hP_int : ∫ x in (-Real.pi)..Real.pi,
        P x * Complex.exp (-11 * Complex.I * (x : ℂ)) = 0 := by
      have hterm : ∀ k ∈ Finset.Icc (-10 : ℤ) 10,
          ∫ x in (-Real.pi)..Real.pi,
            (a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
              Complex.exp (-11 * Complex.I * (x : ℂ)) = 0 := by
        intro k hk
        have hkne : k - 11 ≠ 0 := by
          simp only [Finset.mem_Icc] at hk; omega
        have hrew : (fun x : ℝ ↦ (a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
              Complex.exp (-11 * Complex.I * (x : ℂ))) =
            fun x : ℝ ↦ a k * Complex.exp (Complex.I * ((k - 11 : ℤ) : ℂ) * (x : ℂ)) := by
          funext x
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_mul_pi (k - 11) hkne,
          mul_zero]
      have hsum_zero : ∀ S : Finset ℤ,
          (∀ k ∈ S, ∫ x in (-Real.pi)..Real.pi,
            (a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
              Complex.exp (-11 * Complex.I * (x : ℂ)) = 0) →
          ∫ x in (-Real.pi)..Real.pi,
            (∑ k ∈ S, (a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
              Complex.exp (-11 * Complex.I * (x : ℂ))) = 0 := by
        intro S
        induction S using Finset.cons_induction with
        | empty =>
          intro _; simp
        | cons k s hk ih =>
          intro hS
          simp_rw [Finset.sum_cons]
          rw [intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable
              (continuous_finsetSum _ fun j _ ↦ by fun_prop) _ _),
            hS k (Finset.mem_cons_self k s),
            ih fun j hj ↦ hS j (Finset.mem_cons_of_mem hj), add_zero]
      have hsum_fn : (fun x : ℝ ↦ P x * Complex.exp (-11 * Complex.I * (x : ℂ))) =
          fun x : ℝ ↦ ∑ k ∈ Finset.Icc (-10 : ℤ) 10,
            (a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
              Complex.exp (-11 * Complex.I * (x : ℂ)) := by
        funext x; simp [P, Finset.sum_mul]
      rw [hsum_fn]
      exact hsum_zero (Finset.Icc (-10 : ℤ) 10) hterm
    have hdiff_int : ∫ x in (-Real.pi)..Real.pi,
        hdiff x * Complex.exp (-11 * Complex.I * (x : ℂ)) =
        -((‖u0‖⁻¹ * (2 * Real.pi / 11) : ℝ) : ℂ) * Complex.I := by
      have hrew : (fun x : ℝ ↦ hdiff x * Complex.exp (-11 * Complex.I * (x : ℂ))) =
          fun x : ℝ ↦ ((‖u0‖⁻¹ : ℝ) : ℂ) * ((x : ℂ) * Complex.exp (-11 * Complex.I * (x : ℂ))) -
            P x * Complex.exp (-11 * Complex.I * (x : ℂ)) := by
        funext x; simp only [hdiff, Complex.ofReal_mul]; ring
      rw [hrew, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_x_mul_exp_neg11, hP_int, sub_zero]
      push_cast; ring
    have hnorm_int : ‖u0‖⁻¹ * (2 * Real.pi / 11) ≤
        ∫ x in Set.Ioo (-Real.pi) Real.pi, ‖hdiff x‖ := by
      have h1 : ‖∫ x in Set.Ioo (-Real.pi) Real.pi,
          hdiff x * Complex.exp (-11 * Complex.I * (x : ℂ))‖ = ‖u0‖⁻¹ * (2 * Real.pi / 11) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi_le, hdiff_int]
        rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [← h1]
      have h2 := norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
        (f := fun x : ℝ ↦ hdiff x * Complex.exp (-11 * Complex.I * (x : ℂ)))
      refine h2.trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (-11 * Complex.I * (x : ℂ))‖ = 1 := by
        have : -11 * Complex.I * (x : ℂ) = (((-11 * x : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
    have hcont_hdiff : Continuous hdiff := by
      unfold hdiff P
      refine (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).sub ?_
      exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (by fun_prop)
    have hint1 : IntegrableOn (fun x ↦ ‖hdiff x‖) (Set.Ioo (-Real.pi) Real.pi) volume :=
      (hcont_hdiff.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun x ↦ ‖hdiff x‖ ^ 2) (Set.Ioo (-Real.pi) Real.pi) volume :=
      ((hcont_hdiff.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hcs := sq_integral_le_cauchy_Ioo hint1 hint2
    have hnorm_sq_eq : ∫ x in Set.Ioo (-Real.pi) Real.pi, ‖hdiff x‖ ^ 2 =
        (eLpNorm hdiff 2 (volume.restrict (cubePiOpen1 : Set ℝ))).toReal ^ 2 := by
      have hlint := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
        (μ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)) hcont_hdiff.aestronglyMeasurable
      have hsq_enn : (eLpNorm hdiff 2 (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) ^ (2 : ℝ) =
          ∫⁻ x in Set.Ioo (-Real.pi) Real.pi, ‖hdiff x‖ₑ ^ (2 : ℝ) := by
        rw [hlint, ← ENNReal.rpow_mul]
        norm_num
      have htoReal : (eLpNorm hdiff 2 (volume.restrict (Set.Ioo (-Real.pi) Real.pi))).toReal ^ 2 =
          (∫⁻ x in Set.Ioo (-Real.pi) Real.pi, ‖hdiff x‖ₑ ^ (2 : ℝ)).toReal := by
        rw [← hsq_enn, ← Real.rpow_two, ← ENNReal.toReal_rpow]
      rw [show (cubePiOpen1 : Set ℝ) = Set.Ioo (-Real.pi) Real.pi from rfl, htoReal]
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg ‖hdiff x‖)
        (hcont_hdiff.norm.pow 2).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    have hlow : (‖u0‖⁻¹ * (2 * Real.pi / 11)) ^ 2 ≤
        (2 * Real.pi) * (eLpNorm hdiff 2 (volume.restrict (cubePiOpen1 : Set ℝ))).toReal ^ 2 := by
      rw [← hnorm_sq_eq]
      exact (pow_le_pow_left₀ (by positivity) hnorm_int 2).trans hcs
    have hlhs_val :
        (4 : ℝ) ^ (2 : ℝ) * (1 : ℝ) ^ (-(2 : ℝ) / 2) * (21 : ℝ) ^ (-(2 : ℝ) / 1) = 16 / 441 := by
      rw [Real.rpow_two, Real.one_rpow, mul_one]
      have hneg2 : (-(2 : ℝ) / 1) = (-2 : ℝ) := by norm_num
      rw [hneg2, Real.rpow_neg (by norm_num), Real.rpow_two]
      norm_num
    rw [hlhs_val]
    have hsq_lt : (16 / 441 : ℝ) ^ 2 <
        (eLpNorm hdiff 2 (volume.restrict (cubePiOpen1 : Set ℝ))).toReal ^ 2 := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hstep1 : (16 / 441 : ℝ) ^ 2 < 1 / 605 := by norm_num
      have hstep2 : 1 / 605 < (‖u0‖⁻¹ * (2 * Real.pi / 11)) ^ 2 / (2 * Real.pi) := by
        rw [mul_pow, inv_pow, div_pow, lt_div_iff₀ h2pi_pos]
        have hu_inv : (10 * Real.pi)⁻¹ < (‖u0‖ ^ 2)⁻¹ :=
          inv_strictAnti₀ (pow_pos hu0_pos 2) hu0_sq_lt
        have hpos_num : 0 < (2 * Real.pi) ^ 2 / 11 ^ 2 := by positivity
        have hmul := mul_lt_mul_of_pos_right hu_inv hpos_num
        have hsimp : (10 * Real.pi)⁻¹ * ((2 * Real.pi) ^ 2 / 11 ^ 2) = 2 * Real.pi / 605 := by
          field_simp [Real.pi_pos.ne']; ring
        have h1 : 1 / 605 * (2 * Real.pi) = 2 * Real.pi / 605 := by ring
        linarith
      have hstep3 : (‖u0‖⁻¹ * (2 * Real.pi / 11)) ^ 2 / (2 * Real.pi) ≤
          (eLpNorm hdiff 2 (volume.restrict (cubePiOpen1 : Set ℝ))).toReal ^ 2 :=
        (div_le_iff₀ h2pi_pos).mpr (by linarith)
      linarith
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm hdiff 2 (volume.restrict (cubePiOpen1 : Set ℝ)))]

/-! ### Periodic and Unit-Torus Sobolev Hilbert Spaces -/

/-- Squared Euclidean frequency norm `‖j‖_2^2 = ∑_l (j_l)^2` as a natural number. -/
def freqNormSq (d : ℕ) (j : Fin d → ℤ) : ℕ :=
  ∑ l : Fin d, (j l).natAbs ^ 2

/-- Explicit sum formula for `freqNormSq`. -/
theorem freqNormSq_eq (d : ℕ) (j : Fin d → ℤ) :
    freqNormSq d j = ∑ l : Fin d, (j l).natAbs ^ 2 := by rfl

/-- Cast identity `(freqNormSq d j : ℝ) = ∑_l (j l : ℝ) ^ 2`. -/
theorem freqNormSq_cast_real (d : ℕ) (j : Fin d → ℤ) :
    (freqNormSq d j : ℝ) = ∑ l : Fin d, (j l : ℝ) ^ 2 := by
  simp only [freqNormSq, Nat.cast_sum, Nat.cast_pow]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : ((j l).natAbs : ℝ) ^ 2 = (|(j l : ℝ)|) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_abs, Int.abs_eq_natAbs]
  rw [h1, sq_abs]

/-- `freqNormSq d 0 = 0`. -/
@[simp] theorem freqNormSq_zero (d : ℕ) : freqNormSq d 0 = 0 := by
  simp [freqNormSq]

/-- Periodic Sobolev weight on `[-\pi, \pi]^d`: `w_s(j) = (1 + ‖j‖_2^2)^{s/2}`. -/
noncomputable def sobolevWeight (d : ℕ) (s : ℝ) (j : Fin d → ℤ) : ℝ :=
  (1 + (freqNormSq d j : ℝ)) ^ (s / 2)

/-- Explicit power formula for `sobolevWeight`. -/
theorem sobolevWeight_eq (d : ℕ) (s : ℝ) (j : Fin d → ℤ) :
    sobolevWeight d s j = (1 + (freqNormSq d j : ℝ)) ^ (s / 2) := by rfl

/-- Unit-torus Sobolev weight on `[0, 1]^d`: `w_s^unit(j) = (1 + (2π)^2 ‖j‖_2^2)^{s/2}`. -/
noncomputable def unitTorusWeight (d : ℕ) (s : ℝ) (j : Fin d → ℤ) : ℝ :=
  (1 + (2 * Real.pi) ^ 2 * (freqNormSq d j : ℝ)) ^ (s / 2)

/-- `sobolevWeight d s j > 0`. -/
theorem sobolevWeight_pos (d : ℕ) (s : ℝ) (j : Fin d → ℤ) : 0 < sobolevWeight d s j :=
  Real.rpow_pos_of_pos (by positivity) _

/-- `1 ≤ sobolevWeight d s j` for `0 ≤ s`. -/
theorem one_le_sobolevWeight (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (j : Fin d → ℤ) :
    1 ≤ sobolevWeight d s j :=
  Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (freqNormSq d j)]) (by linarith)

/-- `unitTorusWeight d s j > 0`. -/
theorem unitTorusWeight_pos (d : ℕ) (s : ℝ) (j : Fin d → ℤ) : 0 < unitTorusWeight d s j :=
  Real.rpow_pos_of_pos (by positivity) _

/-- `sobolevWeight d s j ≤ unitTorusWeight d s j` for `0 ≤ s`. -/
theorem sobolevWeight_le_unitTorusWeight (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (j : Fin d → ℤ) :
    sobolevWeight d s j ≤ unitTorusWeight d s j := by
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have h2 : (0 : ℝ) ≤ (freqNormSq d j : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- `1 ≤ unitTorusWeight d s j` for `0 ≤ s`. -/
theorem one_le_unitTorusWeight (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (j : Fin d → ℤ) :
    1 ≤ unitTorusWeight d s j :=
  (one_le_sobolevWeight d hs j).trans (sobolevWeight_le_unitTorusWeight d hs j)

/-- A weighted periodic Sobolev Hilbert space on `𝕋^d` defined by a weight `w : (Fin d → ℤ) → ℝ`,
isometrically modeled by weighted Fourier coefficients `j ↦ w j • c_j ∈ ℓ²(ℤ^d, ℂ)`. -/
@[ext] structure WeightedTorusSobolev (d : ℕ) (w : (Fin d → ℤ) → ℝ) where
  /-- Weighted Fourier coefficient sequence `j ↦ w(j) · c_j` in `ℓ²(ℤ^d, ℂ)`. -/
  toℓ2 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2

namespace WeightedTorusSobolev

variable {d : ℕ} {w : (Fin d → ℤ) → ℝ}

/-- Unweighted `j`-th Fourier coefficient `c_j = w(j)⁻¹ · toℓ2(j)`. -/
noncomputable def coeff (u : WeightedTorusSobolev d w) (j : Fin d → ℤ) : ℂ :=
  ((w j)⁻¹ : ℝ) • u.toℓ2 j

/-- Explicit formula for `WeightedTorusSobolev.coeff`. -/
theorem coeff_eq (u : WeightedTorusSobolev d w) (j : Fin d → ℤ) :
    u.coeff j = ((w j)⁻¹ : ℝ) • u.toℓ2 j := by rfl

noncomputable instance : Zero (WeightedTorusSobolev d w) := ⟨⟨0⟩⟩
noncomputable instance : Add (WeightedTorusSobolev d w) := ⟨fun u v ↦ ⟨u.toℓ2 + v.toℓ2⟩⟩
noncomputable instance : Neg (WeightedTorusSobolev d w) := ⟨fun u ↦ ⟨-u.toℓ2⟩⟩
noncomputable instance : Sub (WeightedTorusSobolev d w) := ⟨fun u v ↦ ⟨u.toℓ2 - v.toℓ2⟩⟩
noncomputable instance : SMul ℂ (WeightedTorusSobolev d w) := ⟨fun c u ↦ ⟨c • u.toℓ2⟩⟩
noncomputable instance : SMul ℕ (WeightedTorusSobolev d w) := ⟨fun n u ↦ ⟨n • u.toℓ2⟩⟩
noncomputable instance : SMul ℤ (WeightedTorusSobolev d w) := ⟨fun z u ↦ ⟨z • u.toℓ2⟩⟩

@[simp] theorem toℓ2_zero : (0 : WeightedTorusSobolev d w).toℓ2 = 0 := rfl
@[simp] theorem toℓ2_add (u v : WeightedTorusSobolev d w) :
    (u + v).toℓ2 = u.toℓ2 + v.toℓ2 := rfl
@[simp] theorem toℓ2_neg (u : WeightedTorusSobolev d w) : (-u).toℓ2 = -u.toℓ2 := rfl
@[simp] theorem toℓ2_sub (u v : WeightedTorusSobolev d w) :
    (u - v).toℓ2 = u.toℓ2 - v.toℓ2 := rfl
@[simp] theorem toℓ2_smul (c : ℂ) (u : WeightedTorusSobolev d w) :
    (c • u).toℓ2 = c • u.toℓ2 := rfl

noncomputable instance : AddCommGroup (WeightedTorusSobolev d w) :=
  Function.Injective.addCommGroup
    (f := (WeightedTorusSobolev.toℓ2 : WeightedTorusSobolev d w → lp (fun _ : Fin d → ℤ ↦ ℂ) 2))
    (fun _ _ h ↦ WeightedTorusSobolev.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : Module ℂ (WeightedTorusSobolev d w) :=
  Function.Injective.module ℂ
    { toFun := WeightedTorusSobolev.toℓ2
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ WeightedTorusSobolev.ext h) (fun _ _ ↦ rfl)

/-- Linear equivalence `WeightedTorusSobolev d w ≃ₗ[ℂ] ℓ²(ℤ^d, ℂ)`. -/
noncomputable def toℓ2LinearEquiv :
    WeightedTorusSobolev d w ≃ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun := toℓ2
  invFun := WeightedTorusSobolev.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance : NormedAddCommGroup (WeightedTorusSobolev d w) :=
  NormedAddCommGroup.induced _ _ (toℓ2LinearEquiv (d := d) (w := w)) toℓ2LinearEquiv.injective

noncomputable instance : NormedSpace ℂ (WeightedTorusSobolev d w) :=
  NormedSpace.induced ℂ _ _ (toℓ2LinearEquiv (d := d) (w := w))

noncomputable instance : InnerProductSpace ℂ (WeightedTorusSobolev d w) :=
  InnerProductSpace.induced (toℓ2LinearEquiv (d := d) (w := w))

/-- Norm equals the `ℓ²` norm of weighted Fourier coefficients. -/
@[simp] theorem norm_toℓ2 (u : WeightedTorusSobolev d w) : ‖u.toℓ2‖ = ‖u‖ := by rfl

/-- Isometric equivalence `WeightedTorusSobolev d w ≃ₗᵢ[ℂ] ℓ²(ℤ^d, ℂ)`. -/
noncomputable def toℓ2Equiv : WeightedTorusSobolev d w ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  { toℓ2LinearEquiv with norm_map' := fun _ ↦ rfl }

noncomputable instance : CompleteSpace (WeightedTorusSobolev d w) :=
  (toℓ2Equiv (d := d) (w := w)).toIsometryEquiv.completeSpace_iff.2 inferInstance

end WeightedTorusSobolev

/-- Periodic Sobolev Hilbert space `H^s_per([-\pi, \pi]^d)` with weight `(1 + ‖j‖_2^2)^{s/2}`. -/
abbrev PeriodicSobolev (d : ℕ) (s : ℝ) := WeightedTorusSobolev d (sobolevWeight d s)

/-- Unit-torus Sobolev Hilbert space `H^s(𝕋^d)` with weight `(1 + (2π)^2 ‖j‖_2^2)^{s/2}`
(Kühn–Sickel–Ullrich normalization on `[0, 1]^d`). -/
abbrev UnitTorusSobolev (d : ℕ) (s : ℝ) := WeightedTorusSobolev d (unitTorusWeight d s)

/-! ### Monotone Frequency Enumeration & Exact Lattice Counts -/

/-- Frequency shell `{j ∈ ℤ^d | ‖j‖_2^2 = k}`. -/
def freqShell (d k : ℕ) : Finset (Fin d → ℤ) :=
  (cubeFreqs d k).filter fun j ↦ freqNormSq d j = k

/-- Every frequency `j : Fin d → ℤ` belongs to `freqShell d (freqNormSq d j)`. -/
theorem mem_freqShell_self (d : ℕ) (j : Fin d → ℤ) : j ∈ freqShell d (freqNormSq d j) := by
  rw [freqShell, Finset.mem_filter, mem_cubeFreqs_iff]
  refine ⟨fun l ↦ ?_, rfl⟩
  have h1 : (j l).natAbs ≤ (j l).natAbs ^ 2 := by nlinarith
  have h2 : (j l).natAbs ^ 2 ≤ freqNormSq d j :=
    Finset.single_le_sum (f := fun i : Fin d ↦ (j i).natAbs ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  constructor <;> omega

/-- Membership in `freqShell d k` is equivalent to `freqNormSq d j = k`. -/
theorem mem_freqShell_iff {d k : ℕ} {j : Fin d → ℤ} :
    j ∈ freqShell d k ↔ freqNormSq d j = k := by
  constructor
  · intro hj; exact (Finset.mem_filter.mp hj).2
  · intro hk; subst hk; exact mem_freqShell_self d j

/-- Cumulative lattice ball count `cumCard d R = |{j ∈ ℤ^d : ‖j‖_2^2 < R}|`. -/
def cumCard (d R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, (freqShell d r).card

/-- `cumCard d R` equals the cardinality of the strict Euclidean ball `{j : ‖j‖_2^2 < R}`. -/
theorem cumCard_eq_card_ball (d R : ℕ) :
    cumCard d R = ((cubeFreqs d R).filter fun j ↦ freqNormSq d j < R).card := by
  rw [cumCard, ← Finset.card_biUnion]
  · congr 1
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_freqShell_iff, Finset.mem_filter,
      mem_cubeFreqs_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨fun l ↦ ?_, hr⟩
      have h1 : (j l).natAbs ≤ (j l).natAbs ^ 2 := by nlinarith
      have h2 : (j l).natAbs ^ 2 ≤ freqNormSq d j :=
        Finset.single_le_sum (f := fun i : Fin d ↦ (j i).natAbs ^ 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
      constructor <;> omega
    · rintro ⟨_, hlt⟩
      exact ⟨freqNormSq d j, hlt, rfl⟩
  · intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    exact hne ((mem_freqShell_iff.mp hj₁).symm.trans (mem_freqShell_iff.mp hj₂))

/-- Monotonicity of `cumCard d`. -/
theorem monotone_cumCard (d : ℕ) : Monotone (cumCard d) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma lt_cumCard_succ_sq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n < cumCard d (n ^ 2 + 1) := by
  rw [cumCard_eq_card_ball]
  let f : Fin (n + 1) → Fin d → ℤ := fun r ↦ Pi.single ⟨0, hd⟩ (r.1 : ℤ)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    have h0 := congrFun heq ⟨0, hd⟩
    simp only [f, Pi.single_eq_same, Int.natCast_inj] at h0
    exact Fin.ext h0
  have hf_sub : Finset.univ.image f ⊆
      (cubeFreqs d (n ^ 2 + 1)).filter fun j ↦ freqNormSq d j < n ^ 2 + 1 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
    rw [Finset.mem_filter, mem_cubeFreqs_iff]
    have hnorm : freqNormSq d (f r) = r.1 ^ 2 := by
      unfold freqNormSq f
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrle : r.1 ≤ n := Nat.lt_succ_iff.mp r.2
    have hsq : r.1 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hrle 2
    refine ⟨fun l ↦ ?_, by omega⟩
    by_cases hl : l = ⟨0, hd⟩
    · subst hl; simp only [f, Pi.single_eq_same]; have : r.1 ≤ r.1 ^ 2 := by nlinarith
      constructor <;> omega
    · simp only [f, Pi.single_eq_of_ne hl]; constructor <;> omega
  have hcard : n + 1 = (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hle := Finset.card_le_card hf_sub
  omega

private noncomputable def shellEquiv (d k : ℕ) :
    Fin (freqShell d k).card ≃ {j : Fin d → ℤ // j ∈ freqShell d k} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (freqShell d k))).symm

private noncomputable def freqIndex (d : ℕ) (j : Fin d → ℤ) : ℕ :=
  cumCard d (freqNormSq d j) +
    ((shellEquiv d (freqNormSq d j)).symm ⟨j, mem_freqShell_self d j⟩).1

private lemma freqIndex_lt (d : ℕ) (j : Fin d → ℤ) :
    freqIndex d j < cumCard d (freqNormSq d j + 1) := by
  unfold freqIndex
  conv_rhs => rw [cumCard, Finset.sum_range_succ, ← cumCard]
  exact Nat.add_lt_add_left ((shellEquiv d (freqNormSq d j)).symm _).2 _

private lemma freqIndex_bijective {d : ℕ} (hd : 1 ≤ d) : Function.Bijective (freqIndex d) := by
  constructor
  · intro j₁ j₂ heq
    have hsame : freqNormSq d j₁ = freqNormSq d j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : freqIndex d j₁ < cumCard d (freqNormSq d j₁ + 1) := freqIndex_lt d j₁
        have h2 : cumCard d (freqNormSq d j₁ + 1) ≤ cumCard d (freqNormSq d j₂) :=
          monotone_cumCard d hlt
        have h3 : cumCard d (freqNormSq d j₂) ≤ freqIndex d j₂ := Nat.le_add_right _ _
        omega
      · have h1 : freqIndex d j₂ < cumCard d (freqNormSq d j₂ + 1) := freqIndex_lt d j₂
        have h2 : cumCard d (freqNormSq d j₂ + 1) ≤ cumCard d (freqNormSq d j₁) :=
          monotone_cumCard d hgt
        have h3 : cumCard d (freqNormSq d j₁) ≤ freqIndex d j₁ := Nat.le_add_right _ _
        omega
    have hsub_eq : ∀ (k : ℕ) (hk₁ : freqNormSq d j₁ = k) (hk₂ : freqNormSq d j₂ = k),
        cumCard d k + ((shellEquiv d k).symm ⟨j₁, mem_freqShell_iff.mpr hk₁⟩).1 =
          cumCard d k + ((shellEquiv d k).symm ⟨j₂, mem_freqShell_iff.mpr hk₂⟩).1 → j₁ = j₂ := by
      intro k hk₁ hk₂ hsum
      have hfin : ((shellEquiv d k).symm ⟨j₁, mem_freqShell_iff.mpr hk₁⟩) =
          ((shellEquiv d k).symm ⟨j₂, mem_freqShell_iff.mpr hk₂⟩) :=
        Fin.ext (by omega)
      have hsub := (shellEquiv d k).symm.injective hfin
      exact congrArg Subtype.val hsub
    have h1 : freqIndex d j₁ = cumCard d (freqNormSq d j₁) +
        ((shellEquiv d (freqNormSq d j₁)).symm ⟨j₁, mem_freqShell_iff.mpr rfl⟩).1 := rfl
    have h2_gen : ∀ (k : ℕ) (hk : freqNormSq d j₂ = k),
        freqIndex d j₂ = cumCard d k +
          ((shellEquiv d k).symm ⟨j₂, mem_freqShell_iff.mpr hk⟩).1 := by
      intro k hk; subst hk; rfl
    have h2 := h2_gen (freqNormSq d j₁) hsame.symm
    exact hsub_eq (freqNormSq d j₁) rfl hsame.symm (by rw [← h1, ← h2, heq])
  · intro n
    have hex : ∃ k : ℕ, n < cumCard d (k + 1) := ⟨n ^ 2, lt_cumCard_succ_sq hd n⟩
    classical
    let k := Nat.find hex
    have hk_lt : n < cumCard d (k + 1) := Nat.find_spec hex
    have hk_ge : cumCard d k ≤ n := by
      cases hk_eq : k with
      | zero => simp [cumCard]
      | succ k' =>
        have hlt_find : k' < Nat.find hex := by omega
        exact Nat.le_of_not_lt (Nat.find_min hex hlt_find)
    have hr_lt : n - cumCard d k < (freqShell d k).card := by
      rw [cumCard, Finset.sum_range_succ, ← cumCard] at hk_lt
      omega
    let jSub := shellEquiv d k ⟨n - cumCard d k, hr_lt⟩
    refine ⟨jSub.1, ?_⟩
    have hj_norm : freqNormSq d jSub.1 = k := mem_freqShell_iff.mp jSub.2
    unfold freqIndex
    have hidx : ((shellEquiv d (freqNormSq d jSub.1)).symm
        ⟨jSub.1, mem_freqShell_self d jSub.1⟩).1 = n - cumCard d k := by
      have hcast : ∀ (k' : ℕ) (hk' : freqNormSq d jSub.1 = k'),
          ((shellEquiv d k').symm ⟨jSub.1, mem_freqShell_iff.mpr hk'⟩).1 =
            ((shellEquiv d (freqNormSq d jSub.1)).symm
              ⟨jSub.1, mem_freqShell_self d jSub.1⟩).1 := by
        intro k' hk'; subst hk'; rfl
      rw [← hcast k hj_norm]
      have hsub_eq : (⟨jSub.1, mem_freqShell_iff.mpr hj_norm⟩ : {j // j ∈ freqShell d k}) = jSub :=
        rfl
      rw [hsub_eq]
      simp [jSub]
    rw [hidx, hj_norm]
    omega

/-- Monotone enumeration `freqEnum d hd : ℕ ≃ (Fin d → ℤ)` sorting `ℤ^d` by `‖j‖_2^2`. -/
noncomputable def freqEnum (d : ℕ) (hd : 1 ≤ d) : ℕ ≃ (Fin d → ℤ) :=
  (Equiv.ofBijective (freqIndex d) (freqIndex_bijective hd)).symm

/-- `freqNormSq d (freqEnum d hd n)` is non-decreasing in `n`. -/
theorem monotone_freqNormSq_freqEnum {d : ℕ} (hd : 1 ≤ d) :
    Monotone fun n : ℕ ↦ freqNormSq d (freqEnum d hd n) := by
  intro a b hab
  by_contra hgt
  push Not at hgt
  have h1 : freqIndex d (freqEnum d hd b) < cumCard d (freqNormSq d (freqEnum d hd b) + 1) :=
    freqIndex_lt d _
  have h2 : cumCard d (freqNormSq d (freqEnum d hd b) + 1) ≤
      cumCard d (freqNormSq d (freqEnum d hd a)) :=
    monotone_cumCard d hgt
  have h3 : cumCard d (freqNormSq d (freqEnum d hd a)) ≤ freqIndex d (freqEnum d hd a) :=
    Nat.le_add_right _ _
  have ha : freqIndex d (freqEnum d hd a) = a := (freqEnum d hd).symm_apply_apply a
  have hb : freqIndex d (freqEnum d hd b) = b := (freqEnum d hd).symm_apply_apply b
  omega

/-- Exact lattice-count equivalence: `‖freqEnum n‖_2^2 < R ↔ n < cumCard d R`. -/
theorem freqNormSq_freqEnum_lt_iff {d : ℕ} (hd : 1 ≤ d) (n R : ℕ) :
    freqNormSq d (freqEnum d hd n) < R ↔ n < cumCard d R := by
  have hn : freqIndex d (freqEnum d hd n) = n := (freqEnum d hd).symm_apply_apply n
  constructor
  · intro hlt
    have h1 := freqIndex_lt d (freqEnum d hd n)
    have h2 := monotone_cumCard d (show freqNormSq d (freqEnum d hd n) + 1 ≤ R by omega)
    omega
  · intro hlt
    by_contra hge
    push Not at hge
    have h1 := monotone_cumCard d hge
    have h2 : cumCard d (freqNormSq d (freqEnum d hd n)) ≤ freqIndex d (freqEnum d hd n) :=
      Nat.le_add_right _ _
    omega

/-! ### Sobolev Embeddings and Exact Diagonal Singular-Value Characterization -/

private noncomputable def invWeightSeq {d : ℕ} (hd : 1 ≤ d)
    (w : (Fin d → ℤ) → ℝ) (hw_ge : ∀ j, 1 ≤ w j) : ℕ → ℝ≥0 :=
  fun n ↦ ⟨(w (freqEnum d hd n))⁻¹, inv_nonneg.mpr (zero_le_one.trans (hw_ge _))⟩

private lemma antitone_invWeightSeq {d : ℕ} (hd : 1 ≤ d) {w : (Fin d → ℤ) → ℝ}
    (hw_ge : ∀ j, 1 ≤ w j)
    (hw_mono : ∀ j₁ j₂, freqNormSq d j₁ ≤ freqNormSq d j₂ → w j₁ ≤ w j₂) :
    Antitone (invWeightSeq hd w hw_ge) := by
  intro a b hab
  change (w (freqEnum d hd b))⁻¹ ≤ (w (freqEnum d hd a))⁻¹
  exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (hw_ge _))
    (hw_mono _ _ (monotone_freqNormSq_freqEnum hd hab))

/-- Normalized Haar product measure on `UnitAddTorus (Fin d)`,
matching `UnitAddTorus.mFourierBasis`. -/
noncomputable abbrev torusHaar (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle

/-- `torusHaar d` agrees with `volume` on `UnitAddTorus (Fin d)`. -/
theorem torusHaar_eq_volume (d : ℕ) :
    torusHaar d = (volume : Measure (UnitAddTorus (Fin d))) := by
  exact TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm

private noncomputable def weightedIsoU {d : ℕ} (hd : 1 ≤ d) (w : (Fin d → ℤ) → ℝ) :
    WeightedTorusSobolev d w ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (WeightedTorusSobolev.toℓ2Equiv).trans
    (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ (freqEnum d hd).symm)

private noncomputable def weightedIsoV {d : ℕ} (hd : 1 ≤ d) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (torusHaar d) :=
  (LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ (freqEnum d hd)).trans
    (UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm

private noncomputable def weightedDiagSeq {d : ℕ} (hd : 1 ≤ d)
    (w : (Fin d → ℤ) → ℝ) (hw_ge : ∀ j, 1 ≤ w j)
    (hw_mono : ∀ j₁ j₂, freqNormSq d j₁ ≤ freqNormSq d j₂ → w j₁ ≤ w j₂) :
    lp (fun _ : ℕ ↦ ℂ) ∞ :=
  lp.ofAntitone ℂ (antitone_invWeightSeq hd hw_ge hw_mono)

private noncomputable def weightedTorusEmbedding {d : ℕ} (hd : 1 ≤ d)
    (w : (Fin d → ℤ) → ℝ) (hw_ge : ∀ j, 1 ≤ w j)
    (hw_mono : ∀ j₁ j₂, freqNormSq d j₁ ≤ freqNormSq d j₂ → w j₁ ≤ w j₂) :
    WeightedTorusSobolev d w →L[ℂ] Lp ℂ 2 (torusHaar d) :=
  ((weightedIsoV hd : _ →L[ℂ] _).comp
    ((lp.diagonalCLM (p := 2) (weightedDiagSeq hd w hw_ge hw_mono)).comp
      (weightedIsoU hd w : _ →L[ℂ] _)))

private lemma sobolevWeight_mono (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ j₁ j₂, freqNormSq d j₁ ≤ freqNormSq d j₂ → sobolevWeight d s j₁ ≤ sobolevWeight d s j₂ :=
  fun _ _ h ↦ Real.rpow_le_rpow (by positivity)
    (by linarith [Nat.cast_le (α := ℝ).mpr h]) (by linarith)

/-- Compact periodic Sobolev embedding `id : PeriodicSobolev d s →L[ℂ] L²(𝕋^d)`. -/
noncomputable def periodicSobolevEmbedding (d : ℕ) (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    PeriodicSobolev d s →L[ℂ] Lp ℂ 2 (torusHaar d) :=
  weightedTorusEmbedding hd (sobolevWeight d s) (one_le_sobolevWeight d hs)
    (sobolevWeight_mono d hs)

/-- Compact unit-torus Sobolev embedding `id : UnitTorusSobolev d s →L[ℂ] L²(𝕋^d)`. -/
noncomputable def unitTorusSobolevEmbedding (d : ℕ) (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    UnitTorusSobolev d s →L[ℂ] Lp ℂ 2 (torusHaar d) :=
  weightedTorusEmbedding hd (unitTorusWeight d s) (one_le_unitTorusWeight d hs)
    (fun _ _ h ↦ Real.rpow_le_rpow (by positivity)
      (by nlinarith [Nat.cast_le (α := ℝ).mpr h, sq_nonneg (2 * Real.pi)]) (by linarith))

/-- The Fourier coefficient of `weightedTorusEmbedding u` at frequency `j` equals `u.coeff j`. -/
private lemma mFourierCoeff_weightedTorusEmbedding {d : ℕ} (hd : 1 ≤ d)
    (w : (Fin d → ℤ) → ℝ) (hw_ge : ∀ j, 1 ≤ w j)
    (hw_mono : ∀ j₁ j₂, freqNormSq d j₁ ≤ freqNormSq d j₂ → w j₁ ≤ w j₂)
    (u : WeightedTorusSobolev d w) (j : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (weightedTorusEmbedding hd w hw_ge hw_mono u) j = u.coeff j := by
  rw [← UnitAddTorus.mFourierBasis_repr]
  dsimp only [weightedTorusEmbedding, weightedIsoU, weightedIsoV, weightedDiagSeq]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (UnitAddTorus.mFourierBasis (d := Fin d)).repr
    ((UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm
      ((LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ (freqEnum d hd))
        ((lp.diagonalCLM (p := 2)
          (lp.ofAntitone ℂ (antitone_invWeightSeq hd hw_ge hw_mono)))
          ((LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ (freqEnum d hd).symm)
            (WeightedTorusSobolev.toℓ2Equiv u))))) j = u.coeff j
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.lpCongrLeft_apply,
    lp.diagonalCLM_apply, lp.ofAntitone_apply, LinearIsometryEquiv.lpCongrLeft_apply]
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply, invWeightSeq, WeightedTorusSobolev.coeff,
    Complex.real_smul]
  rfl

/-- Fourier coefficient of `periodicSobolevEmbedding d hd hs u` at `j` equals `u.coeff j`. -/
theorem mFourierCoeff_periodicSobolevEmbedding {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (u : PeriodicSobolev d s) (j : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (periodicSobolevEmbedding d hd hs u) j = u.coeff j :=
  mFourierCoeff_weightedTorusEmbedding hd _ _ _ u j

private lemma singularValue_iso_conj {H₁ H₂ K₁ K₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup K₁] [NormedSpace ℂ K₁]
    [NormedAddCommGroup K₂] [NormedSpace ℂ K₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (V : K₁ ≃ₗᵢ[ℂ] K₂) (T : H₂ →L[ℂ] K₁) (n : ℕ) :
    ((V : K₁ →L[ℂ] K₂).comp (T.comp (U : H₁ →L[ℂ] H₂))).singularValue n = T.singularValue n := by
  have h1 := ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one
    (A := (V : K₁ →L[ℂ] K₂)) (B := (U : H₁ →L[ℂ] H₂))
    (V.toLinearIsometry.norm_toContinuousLinearMap_le)
    (U.toLinearIsometry.norm_toContinuousLinearMap_le) T n
  have h2 := ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one
    (A := (V.symm : K₂ →L[ℂ] K₁)) (B := (U.symm : H₂ →L[ℂ] H₁))
    (V.symm.toLinearIsometry.norm_toContinuousLinearMap_le)
    (U.symm.toLinearIsometry.norm_toContinuousLinearMap_le)
    ((V : K₁ →L[ℂ] K₂).comp (T.comp (U : H₁ →L[ℂ] H₂))) n
  have hcomp : (V.symm : K₂ →L[ℂ] K₁).comp
      (((V : K₁ →L[ℂ] K₂).comp (T.comp (U : H₁ →L[ℂ] H₂))).comp (U.symm : H₂ →L[ℂ] H₁)) = T := by
    ext x; simp
  rw [hcomp] at h2
  exact le_antisymm h1 h2

private lemma approxNumber_weightedTorusEmbedding_eq {d : ℕ} (hd : 1 ≤ d)
    (w : (Fin d → ℤ) → ℝ) (hw_ge : ∀ j, 1 ≤ w j)
    (hw_mono : ∀ j₁ j₂, freqNormSq d j₁ ≤ freqNormSq d j₂ → w j₁ ≤ w j₂) (n : ℕ) :
    (approxNumber (weightedTorusEmbedding hd w hw_ge hw_mono) n : ℝ) =
      (w (freqEnum d hd n))⁻¹ := by
  unfold approxNumber weightedTorusEmbedding weightedDiagSeq
  rw [singularValue_iso_conj, lp.singularValue_diagonalCLM_ofAntitone]
  rfl

/-- Exact approximation number of `periodicSobolevEmbedding`:
`a_n(id : PeriodicSobolev d s → L²(𝕋^d)) = (1 + ‖freqEnum n‖_2^2)^{-s/2}`. -/
theorem approxNumber_periodicSobolevEmbedding_eq {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (n : ℕ) :
    (approxNumber (periodicSobolevEmbedding d hd hs) n : ℝ) =
      (sobolevWeight d s (freqEnum d hd n))⁻¹ :=
  approxNumber_weightedTorusEmbedding_eq hd _ _ _ n

/-- Exact approximation number of `unitTorusSobolevEmbedding`:
`a_n(id : UnitTorusSobolev d s → L²(𝕋^d)) = (1 + (2π)^2 ‖freqEnum n‖_2^2)^{-s/2}`. -/
theorem approxNumber_unitTorusSobolevEmbedding_eq {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (n : ℕ) :
    (approxNumber (unitTorusSobolevEmbedding d hd hs) n : ℝ) =
      (unitTorusWeight d s (freqEnum d hd n))⁻¹ :=
  approxNumber_weightedTorusEmbedding_eq hd _ _ _ n

/-- Optimal rank-`≤ n` Fourier projection operator onto the `n` lowest-`‖j‖_2` frequencies
`{freqEnum 0, ..., freqEnum (n - 1)}` (`main.tex:1151`). -/
noncomputable def periodicSobolevFourierProj (d : ℕ) (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    PeriodicSobolev d s →L[ℂ] Lp ℂ 2 (torusHaar d) :=
  ((weightedIsoV hd : _ →L[ℂ] _).comp
    ((lp.diagonalTruncation (p := 2)
        (weightedDiagSeq hd (sobolevWeight d s) (one_le_sobolevWeight d hs)
          (sobolevWeight_mono d hs))
        (Finset.range n)).comp
      (weightedIsoU hd (sobolevWeight d s) : _ →L[ℂ] _)))

private lemma rank_comp_comp_le.{u} {H₁ H₂ K₁ K₂ : Type u}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup K₁] [NormedSpace ℂ K₁]
    [NormedAddCommGroup K₂] [NormedSpace ℂ K₂]
    (V : K₁ →L[ℂ] K₂) (T : H₂ →L[ℂ] K₁) (U : H₁ →L[ℂ] H₂) :
    (V.comp (T.comp U)).rank ≤ T.rank :=
  (LinearMap.rank_comp_le_right ((T.comp U) : H₁ →ₗ[ℂ] K₁) (V : K₁ →ₗ[ℂ] K₂)).trans
    (LinearMap.rank_comp_le_left (U : H₁ →ₗ[ℂ] H₂) (T : H₂ →ₗ[ℂ] K₁))

private lemma nnnorm_iso_conj {H₁ H₂ K₁ K₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup K₁] [NormedSpace ℂ K₁]
    [NormedAddCommGroup K₂] [NormedSpace ℂ K₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (V : K₁ ≃ₗᵢ[ℂ] K₂) (S : H₂ →L[ℂ] K₁) :
    ‖(V : K₁ →L[ℂ] K₂).comp (S.comp (U : H₁ →L[ℂ] H₂))‖₊ = ‖S‖₊ := by
  apply NNReal.eq
  change ‖(V : K₁ →L[ℂ] K₂).comp (S.comp (U : H₁ →L[ℂ] H₂))‖ = ‖S‖
  have hle1 : ‖(V : K₁ →L[ℂ] K₂).comp (S.comp (U : H₁ →L[ℂ] H₂))‖ ≤ ‖S‖ := by
    calc ‖(V : K₁ →L[ℂ] K₂).comp (S.comp (U : H₁ →L[ℂ] H₂))‖
        ≤ ‖(V : K₁ →L[ℂ] K₂)‖ * ‖S.comp (U : H₁ →L[ℂ] H₂)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖S‖ * ‖(U : H₁ →L[ℂ] H₂)‖) := by
          gcongr
          · exact V.toLinearIsometry.norm_toContinuousLinearMap_le
          · exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖S‖ * 1) := by
          gcongr; exact U.toLinearIsometry.norm_toContinuousLinearMap_le
      _ = ‖S‖ := by ring
  have hle2 : ‖S‖ ≤ ‖(V : K₁ →L[ℂ] K₂).comp (S.comp (U : H₁ →L[ℂ] H₂))‖ := by
    have hback : S = (V.symm : K₂ →L[ℂ] K₁).comp
        (((V : K₁ →L[ℂ] K₂).comp (S.comp (U : H₁ →L[ℂ] H₂))).comp (U.symm : H₂ →L[ℂ] H₁)) := by
      ext x; simp
    conv_lhs => rw [hback]
    calc ‖(V.symm : K₂ →L[ℂ] K₁).comp _‖
        ≤ ‖(V.symm : K₂ →L[ℂ] K₁)‖ *
            ‖(((V : K₁ →L[ℂ] K₂).comp (S.comp (U : H₁ →L[ℂ] H₂))).comp
              (U.symm : H₂ →L[ℂ] H₁))‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖(V : K₁ →L[ℂ] K₂).comp (S.comp (U : H₁ →L[ℂ] H₂))‖ *
            ‖(U.symm : H₂ →L[ℂ] H₁)‖) := by
          gcongr
          · exact V.symm.toLinearIsometry.norm_toContinuousLinearMap_le
          · exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖(V : K₁ →L[ℂ] K₂).comp (S.comp (U : H₁ →L[ℂ] H₂))‖ * 1) := by
          gcongr; exact U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      _ = ‖(V : K₁ →L[ℂ] K₂).comp (S.comp (U : H₁ →L[ℂ] H₂))‖ := by ring
  exact le_antisymm hle1 hle2

/-- `periodicSobolevFourierProj` has rank at most `n` and attains `a_n` exactly
(`main.tex:1151`). -/
theorem periodicSobolevFourierProj_optimal {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (periodicSobolevFourierProj d hd hs n).rank ≤ n ∧
      ‖periodicSobolevEmbedding d hd hs - periodicSobolevFourierProj d hd hs n‖₊ =
        approxNumber (periodicSobolevEmbedding d hd hs) n := by
  let U := weightedIsoU hd (sobolevWeight d s)
  let V := weightedIsoV hd
  let dSeq := weightedDiagSeq hd (sobolevWeight d s) (one_le_sobolevWeight d hs)
    (sobolevWeight_mono d hs)
  let D := lp.diagonalCLM (p := 2) dSeq
  let T := lp.diagonalTruncation (p := 2) dSeq (Finset.range n)
  have hsub : periodicSobolevEmbedding d hd hs - periodicSobolevFourierProj d hd hs n =
      (V : _ →L[ℂ] _).comp ((D - T).comp (U : _ →L[ℂ] _)) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rfl
  constructor
  · exact (rank_comp_comp_le V.toLinearIsometry.toContinuousLinearMap T
      U.toLinearIsometry.toContinuousLinearMap).trans
      (lp.rank_diagonalTruncation_range_le dSeq n)
  · rw [hsub, nnnorm_iso_conj U V (D - T)]
    have hnorm_dSeq : ∀ i : ℕ, ‖dSeq i‖ =
        (invWeightSeq hd (sobolevWeight d s) (one_le_sobolevWeight d hs) i : ℝ) := by
      intro i
      dsimp only [dSeq, weightedDiagSeq]
      rw [lp.ofAntitone_apply, RCLike.norm_ofReal, abs_of_nonneg (NNReal.coe_nonneg _)]
    have hant : Antitone fun i : ℕ ↦ ‖dSeq i‖ := by
      intro a b hab
      dsimp only
      rw [hnorm_dSeq a, hnorm_dSeq b]
      exact antitone_invWeightSeq hd (one_le_sobolevWeight d hs) (sobolevWeight_mono d hs) hab
    rw [lp.nnnorm_diagonalCLM_sub_diagonalTruncation_range dSeq hant n]
    apply NNReal.eq
    rw [approxNumber_periodicSobolevEmbedding_eq hd hs n, coe_nnNorm, hnorm_dSeq n]
    rfl

/-- Lattice-count upper bound for `PeriodicSobolev`: if `cumCard d R ≤ n`, then
`a_n ≤ (1 + R)^{-s/2}`. -/
theorem approxNumber_periodicSobolev_le_of_cumCard_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    {n R : ℕ} (hcard : cumCard d R ≤ n) :
    (approxNumber (periodicSobolevEmbedding d hd hs) n : ℝ) ≤ (1 + (R : ℝ)) ^ (-s / 2) := by
  rw [approxNumber_periodicSobolevEmbedding_eq hd hs n, sobolevWeight,
    ← Real.rpow_neg (by positivity)]
  have hge : R ≤ freqNormSq d (freqEnum d hd n) := by
    by_contra hlt
    push Not at hlt
    have := (freqNormSq_freqEnum_lt_iff hd n R).mp hlt
    omega
  have hcast : (R : ℝ) ≤ (freqNormSq d (freqEnum d hd n) : ℝ) := Nat.cast_le.mpr hge
  have hneg : -(s / 2) = -s / 2 := by ring
  rw [hneg]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- Lattice-count upper bound for `UnitTorusSobolev`: if `cumCard d R ≤ n`, then
`a_n ≤ (1 + (2π)^2 R)^{-s/2}`. -/
theorem approxNumber_unitTorusSobolev_le_of_cumCard_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    {n R : ℕ} (hcard : cumCard d R ≤ n) :
    (approxNumber (unitTorusSobolevEmbedding d hd hs) n : ℝ) ≤
      (1 + (2 * Real.pi) ^ 2 * (R : ℝ)) ^ (-s / 2) := by
  rw [approxNumber_unitTorusSobolevEmbedding_eq hd hs n, unitTorusWeight,
    ← Real.rpow_neg (by positivity)]
  have hge : R ≤ freqNormSq d (freqEnum d hd n) := by
    by_contra hlt
    push Not at hlt
    have := (freqNormSq_freqEnum_lt_iff hd n R).mp hlt
    omega
  have hcast : (R : ℝ) ≤ (freqNormSq d (freqEnum d hd n) : ℝ) := Nat.cast_le.mpr hge
  have hneg : -(s / 2) = -s / 2 := by ring
  rw [hneg]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg (2 * Real.pi)])
    (by linarith)

/-- Lattice-count lower bound for `PeriodicSobolev`: if `n < cumCard d (R + 1)`, then
`(1 + R)^{-s/2} ≤ a_n`. -/
theorem le_approxNumber_periodicSobolev_of_lt_cumCard {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    {n R : ℕ} (hcard : n < cumCard d (R + 1)) :
    (1 + (R : ℝ)) ^ (-s / 2) ≤ (approxNumber (periodicSobolevEmbedding d hd hs) n : ℝ) := by
  rw [approxNumber_periodicSobolevEmbedding_eq hd hs n, sobolevWeight,
    ← Real.rpow_neg (by positivity)]
  have hle : freqNormSq d (freqEnum d hd n) ≤ R :=
    Nat.lt_succ_iff.mp ((freqNormSq_freqEnum_lt_iff hd n (R + 1)).mpr hcard)
  have hcast : (freqNormSq d (freqEnum d hd n) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hle
  have hneg : -(s / 2) = -s / 2 := by ring
  rw [hneg]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-! ### Counterexample B: Constant `4^s` in Branch 2 of Lemma `lem:error` (`main.tex:1148`) -/

private lemma card_signed_hamming_le_cumCard (d k : ℕ) :
    Nat.choose d k * 2 ^ k ≤ cumCard d (k + 1) := by
  rw [cumCard_eq_card_ball]
  let P := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  let vec : Finset (Fin d) → Finset (Fin d) → Fin d → ℤ :=
    fun S A l ↦ if l ∈ A then 1 else if l ∈ S then -1 else 0
  let T : Finset (Fin d → ℤ) :=
    P.biUnion fun S ↦ (Finset.powerset S).image (vec S)
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin d)))
      (fun S ↦ (Finset.powerset S).image (vec S)) := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    rcases Finset.mem_image.mp hj₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨A₂, hA₂, heq⟩
    have hA₁S : A₁ ⊆ S₁ := Finset.mem_powerset.mp hA₁
    have hA₂S : A₂ ⊆ S₂ := Finset.mem_powerset.mp hA₂
    apply hne
    ext l
    have hl := congrFun heq l
    simp only [vec] at hl
    by_cases h1 : l ∈ S₁ <;> by_cases h2 : l ∈ S₂
    · simp [h1, h2]
    · have : l ∉ A₂ := fun h ↦ h2 (hA₂S h)
      by_cases hA1 : l ∈ A₁ <;> simp [h1, h2, hA1, this] at hl
    · have : l ∉ A₁ := fun h ↦ h1 (hA₁S h)
      by_cases hA2 : l ∈ A₂ <;> simp [h1, h2, hA2, this] at hl
    · simp [h1, h2]
  have hcard_T : T.card = Nat.choose d k * 2 ^ k := by
    rw [Finset.card_biUnion hdisj]
    have hinner : ∀ S ∈ P, ((Finset.powerset S).image (vec S)).card = 2 ^ k := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_powerset, hScard]
      · intro A₁ hA₁ A₂ hA₂ heq
        ext l
        have hl := congrFun heq l
        simp only [vec] at hl
        by_cases h1 : l ∈ A₁ <;> by_cases h2 : l ∈ A₂
        · simp [h1, h2]
        · by_cases hS' : l ∈ S <;> simp [h1, h2, hS'] at hl
        · by_cases hS' : l ∈ S <;> simp [h1, h2, hS'] at hl
        · simp [h1, h2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hsub : T ⊆ (cubeFreqs d (k + 1)).filter fun j ↦ freqNormSq d j < k + 1 := by
    intro j hj
    rcases Finset.mem_biUnion.mp hj with ⟨S, hS, hjS⟩
    rcases Finset.mem_image.mp hjS with ⟨A, hA, rfl⟩
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.mem_filter, mem_cubeFreqs_iff]
    have hnorm : freqNormSq d (vec S A) = k := by
      unfold freqNormSq
      have hterm : ∀ l : Fin d, (vec S A l).natAbs ^ 2 = if l ∈ S then 1 else 0 := by
        intro l
        by_cases hlS : l ∈ S
        · by_cases hlA : l ∈ A <;> simp [vec, hlS, hlA]
        · have hlA : l ∉ A := fun h ↦ hlS (hAS h)
          simp [vec, hlS, hlA]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hScard,
        Nat.cast_id]
    refine ⟨fun l ↦ ?_, by omega⟩
    by_cases hlA : l ∈ A
    · simp only [vec, hlA, ↓reduceIte]; constructor <;> omega
    · by_cases hlS : l ∈ S
      · simp only [vec, hlA, hlS, ↓reduceIte]; constructor <;> omega
      · simp only [vec, hlA, hlS, ↓reduceIte]; constructor <;> omega
  rw [← hcard_T]
  exact Finset.card_le_card hsub

/-- **Counterexample B (`main.tex:1148`)**:
On the `[-\pi, \pi]^d` periodic Sobolev space `PeriodicSobolev d s` (`(1 + ‖j‖_2^2)^{s/2}`),
for `d = 113`, `n = 2^{113}` (`n ≥ 2^d`), and EVERY `s > 0`, the `n`-th approximation number
strictly exceeds the constant-`4^s` Branch-2 bound `4^s d^{-s/2} n^{-s/d}` of Lemma `lem:error`
(witnessed by signed Hamming-weight-`27` vectors, since `C(113, 27) · 2^{27} > 2^{113}` while
`1 + 27 = 28 < 113 / 4`). -/
theorem counterexample_lem_error_const_four {s : ℝ} (hs : 0 < s) :
    (4 : ℝ) ^ s * (113 : ℝ) ^ (-s / 2) * ((2 ^ 113 : ℕ) : ℝ) ^ (-s / 113) <
      (approxNumber (periodicSobolevEmbedding 113 (by norm_num) hs.le) (2 ^ 113) : ℝ) := by
  have hchoose_gt : 2 ^ 113 < Nat.choose 113 27 * 2 ^ 27 := by
    have hdesc : Nat.descFactorial 113 27 = Nat.factorial 27 * Nat.choose 113 27 :=
      Nat.descFactorial_eq_factorial_mul_choose 113 27
    have hnum : 2 ^ 86 * Nat.factorial 27 < Nat.descFactorial 113 27 := by
      norm_num [Nat.factorial, Nat.descFactorial]
    have hmul : 2 ^ 86 * Nat.factorial 27 * 2 ^ 27 <
        Nat.factorial 27 * Nat.choose 113 27 * 2 ^ 27 := by
      rw [← hdesc]
      exact Nat.mul_lt_mul_of_pos_right hnum (by positivity)
    have hfac_pos : 0 < Nat.factorial 27 := Nat.factorial_pos 27
    have hrew : 2 ^ 113 * Nat.factorial 27 < (Nat.choose 113 27 * 2 ^ 27) * Nat.factorial 27 := by
      calc 2 ^ 113 * Nat.factorial 27
          = 2 ^ 86 * Nat.factorial 27 * 2 ^ 27 := by ring
        _ < Nat.factorial 27 * Nat.choose 113 27 * 2 ^ 27 := hmul
        _ = (Nat.choose 113 27 * 2 ^ 27) * Nat.factorial 27 := by ring
    exact Nat.lt_of_mul_lt_mul_right hrew
  have hlt_cum : 2 ^ 113 < cumCard 113 28 :=
    lt_of_lt_of_le hchoose_gt (card_signed_hamming_le_cumCard 113 27)
  have hlow := le_approxNumber_periodicSobolev_of_lt_cumCard (d := 113) (by norm_num) hs.le hlt_cum
  refine lt_of_lt_of_le ?_ hlow
  have h2pow : ((2 ^ 113 : ℕ) : ℝ) ^ (-s / 113) = (2 : ℝ) ^ (-s) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 113,
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have h4eq : (4 : ℝ) ^ s * (2 : ℝ) ^ (-s) = (4 : ℝ) ^ (s / 2) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hlhs_eq : (4 : ℝ) ^ s * (113 : ℝ) ^ (-s / 2) * ((2 ^ 113 : ℕ) : ℝ) ^ (-s / 113) =
      (113 / 4 : ℝ) ^ (-s / 2) := by
    rw [h2pow, mul_right_comm, h4eq, Real.div_rpow (by norm_num) (by norm_num)]
    have h4neg : (4 : ℝ) ^ (-s / 2) = ((4 : ℝ) ^ (s / 2))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
    rw [h4neg, div_inv_eq_mul, mul_comm]
  rw [hlhs_eq]
  have h28 : (1 + ((27 : ℕ) : ℝ)) = 28 := by norm_num
  rw [h28]
  exact Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)

end Papers.arxiv_2602_09718
