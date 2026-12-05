module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Papers.arxiv_2610_13916.DoublingDynamics

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Periodic Sobolev Kernel, Real Trigonometric Basis, and RKHS Realization on `[0, 1)`

This module formalizes the measure-preserving equivalence between `UnitAddCircle` and
`Set.Ico (0 : ℝ) 1`, the periodic Sobolev reproducing kernel $k(x, y)$ and its Kolmogorov
reproducing kernel Hilbert space `PeriodicSobolevRKHS`, the real trigonometric orthonormal
`HilbertBasis` of $L^2([0, 1))$, and the scaled trigonometric `HilbertBasis` of
`PeriodicSobolevRKHS` from Appendix B.4 (`expanding_map.tex`) of Kachaiev, Brogat-Motte, Villa,
and Rosasco (`arXiv:2610.13916v1`).

## Main declarations

- `unitAddCircleEquivIcoZeroOne`,
  `measurePreserving_unitAddCircleEquivIcoZeroOne`: measurable, measure-preserving
  equivalence between `UnitAddCircle` and `Set.Ico (0 : ℝ) 1`.
- `sobolevModeWeight`, `sobolevFeatureBound`,
  `periodicSobolevKernel`, `PeriodicSobolevRKHS`,
  `periodicSobolevFeature`: periodic Sobolev Fourier weights
  $a_m = (1 + m^2)^{-1}$, feature norm bound $\kappa = (\sum_{m \in \mathbb{Z}} a_m)^{1/2}$,
  real periodic Sobolev kernel $k(x, y)$, Kolmogorov RKHS structure, separability, and continuous
  constant-norm canonical feature map.
- `realTrigFun`, `realTrigBasis`,
  `periodicSobolevRKHSEquivLp`, `rkhsSobolevBasis`: real trigonometric
  orthonormal `HilbertBasis` of $L^2([0, 1))$ and scaled trigonometric `HilbertBasis` of
  `PeriodicSobolevRKHS`.

## Source correspondence

- `expanding_map.tex`:
  - `\label{eq:nd-kernel}`, `\label{eq:nd-feature-bound}` (`expanding_map.tex:15-22, 127-149`):
    `sobolevModeWeight`, `sobolevFeatureBound`,
    `periodicSobolevKernel`, `periodicSobolevKernel_eq_complex_tsum`,
    `posSemidef_periodicSobolevKernel`, `PeriodicSobolevRKHS`,
    `periodicSobolevFeature`, `norm_periodicSobolevFeature`,
    `separableSpace_periodicSobolevRKHS`.
  - Real trigonometric $L^2([0, 1))$ and RKHS bases (`expanding_map.tex:130-143`):
    `realTrigFun`, `integral_realTrigFun_mul`,
    `realTrigBasis`, `rkhsSobolevBasis`,
    `rkhsSobolevBasis_apply`.

-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Measure-preserving equivalence between `UnitAddCircle` and `Set.Ico (0 : ℝ) 1` -/

/-- Measurable equivalence between `UnitAddCircle` and `Set.Ico (0 : ℝ) 1` induced by
`AddCircle.measurableEquivIco 1 0`. -/
def unitAddCircleEquivIcoZeroOne : UnitAddCircle ≃ᵐ Set.Ico (0 : ℝ) 1 where
  toFun θ := ⟨(AddCircle.equivIco (1 : ℝ) 0 θ : ℝ), by
    have hmem := (AddCircle.equivIco (1 : ℝ) 0 θ).2
    simpa only [zero_add] using hmem⟩
  invFun x := ((x : ℝ) : UnitAddCircle)
  left_inv θ := (AddCircle.equivIco (1 : ℝ) 0).left_inv θ
  right_inv x := Subtype.ext <| by
    change (AddCircle.equivIco (1 : ℝ) 0 ((x : ℝ) : UnitAddCircle) : ℝ) = (x : ℝ)
    exact AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using x.2)
  measurable_toFun :=
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable).subtype_mk
      (h := fun θ ↦ by
        have hmem := (AddCircle.equivIco (1 : ℝ) 0 θ).2
        change (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) ∈ Set.Ico (0 : ℝ) 1
        simpa only [zero_add] using hmem)
  measurable_invFun := AddCircle.measurable_mk'.comp measurable_subtype_coe

@[simp, grind =]
theorem coe_unitAddCircleEquivIcoZeroOne (θ : UnitAddCircle) :
    ((unitAddCircleEquivIcoZeroOne θ : Set.Ico (0 : ℝ) 1) : ℝ) =
      (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) :=
  rfl

@[simp, grind =]
theorem unitAddCircleEquivIcoZeroOne_symm_apply (x : Set.Ico (0 : ℝ) 1) :
    unitAddCircleEquivIcoZeroOne.symm x = ((x : ℝ) : UnitAddCircle) :=
  rfl

/-- `unitAddCircleEquivIcoZeroOne` preserves volume between `UnitAddCircle` and
`Set.Ico (0 : ℝ) 1`. -/
theorem measurePreserving_unitAddCircleEquivIcoZeroOne :
    MeasurePreserving unitAddCircleEquivIcoZeroOne
      (volume : Measure UnitAddCircle) (volume : Measure (Set.Ico (0 : ℝ) 1)) := by
  refine ⟨unitAddCircleEquivIcoZeroOne.measurable, ?_⟩
  have hemb : MeasurableEmbedding ((↑) : Set.Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hcomp :
      (((↑) : Set.Ico (0 : ℝ) 1 → ℝ) ∘ unitAddCircleEquivIcoZeroOne) =
        fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) :=
    funext fun θ ↦ coe_unitAddCircleEquivIcoZeroOne θ
  have hmap :
      ((volume : Measure UnitAddCircle).map unitAddCircleEquivIcoZeroOne).map
        ((↑) : Set.Ico (0 : ℝ) 1 → ℝ) =
        ((volume : Measure (Set.Ico (0 : ℝ) 1)).map ((↑) : Set.Ico (0 : ℝ) 1 → ℝ)) := by
    rw [Measure.map_map measurable_subtype_coe unitAddCircleEquivIcoZeroOne.measurable,
      show (volume : Measure (Set.Ico (0 : ℝ) 1)) = Measure.comap Subtype.val volume from rfl,
      map_comap_subtype_coe measurableSet_Ico, hcomp]
    have h := AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0
    simpa only [zero_add] using h
  ext s hs
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ (((↑) : Set.Ico (0 : ℝ) 1 → ℝ) '' s)) hmap
  simpa only [hemb.map_apply, Set.preimage_image_eq _ Subtype.val_injective] using h1

/-! ### 2. Periodic Sobolev kernel and Fourier series representations -/

/-- Periodic Sobolev Fourier weight $a_m = (1 + m^2)^{-1}$ for $m \in \mathbb{Z}$. -/
def sobolevModeWeight (m : ℤ) : ℝ := 1 / (1 + (m : ℝ) ^ 2)

/-- Definitional unfolding of `sobolevModeWeight`. -/
theorem sobolevModeWeight_def (m : ℤ) : sobolevModeWeight m = 1 / (1 + (m : ℝ) ^ 2) := rfl

@[simp, grind =]
theorem sobolevModeWeight_zero : sobolevModeWeight 0 = 1 := by simp [sobolevModeWeight]

@[simp, grind =]
theorem sobolevModeWeight_neg (m : ℤ) : sobolevModeWeight (-m) = sobolevModeWeight m := by
  simp [sobolevModeWeight]

/-- Every Sobolev mode weight $a_m$ is strictly positive. -/
theorem sobolevModeWeight_pos (m : ℤ) : 0 < sobolevModeWeight m := by
  rw [sobolevModeWeight]; positivity

/-- Every Sobolev mode weight $a_m$ is nonnegative. -/
theorem sobolevModeWeight_nonneg (m : ℤ) : 0 ≤ sobolevModeWeight m := (sobolevModeWeight_pos m).le

/-- Every Sobolev mode weight $a_m$ is at most $1$. -/
theorem sobolevModeWeight_le_one (m : ℤ) : sobolevModeWeight m ≤ 1 := by
  rw [sobolevModeWeight, div_le_one (by positivity)]; linarith [sq_nonneg (m : ℝ)]

/-- The periodic Sobolev mode weights $(1 + m^2)^{-1}$ are summable over $\mathbb{Z}$. -/
theorem summable_sobolevModeWeight : Summable sobolevModeWeight := by
  have hpos : Summable fun n : ℕ ↦ sobolevModeWeight ((n + 1 : ℕ) : ℤ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ sobolevModeWeight_nonneg _) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    simpa [sobolevModeWeight] using
      one_div_le_one_div_of_le hn_pos (le_add_of_nonneg_left zero_le_one)
  have hnat : Summable fun n : ℕ ↦ sobolevModeWeight (n : ℤ) := (summable_nat_add_iff 1).mp hpos
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hnat, by simpa only [sobolevModeWeight_neg] using hnat⟩

/-- Uniform RKHS feature norm bound $\kappa = (\sum_{m \in \mathbb{Z}} a_m)^{1/2}$. -/
def sobolevFeatureBound : ℝ := Real.sqrt (∑' m : ℤ, sobolevModeWeight m)

/-- Definitional unfolding of `sobolevFeatureBound`. -/
theorem sobolevFeatureBound_def :
    sobolevFeatureBound = Real.sqrt (∑' m : ℤ, sobolevModeWeight m) := rfl

/-- Strict positivity of the periodic Sobolev feature bound $\kappa > 0$. -/
theorem sobolevFeatureBound_pos : 0 < sobolevFeatureBound := by
  rw [sobolevFeatureBound, Real.sqrt_pos]
  linarith [summable_sobolevModeWeight.le_tsum 0 fun m _ ↦ sobolevModeWeight_nonneg m,
    sobolevModeWeight_zero]

/-- Nonnegativity of `sobolevFeatureBound`. -/
theorem sobolevFeatureBound_nonneg : 0 ≤ sobolevFeatureBound := sobolevFeatureBound_pos.le

/-- Squared feature bound identity $\kappa^2 = \sum_{m \in \mathbb{Z}} a_m$. -/
theorem sobolevFeatureBound_sq : sobolevFeatureBound ^ 2 = ∑' m : ℤ, sobolevModeWeight m :=
  Real.sq_sqrt (_root_.tsum_nonneg fun m ↦ sobolevModeWeight_nonneg m)

/-- Real periodic Sobolev reproducing kernel
$k(x, y) = \sum_{m \in \mathbb{Z}} (1 + m^2)^{-1} \cos(2\pi m (x - y))$ on `[0, 1)`. -/
def periodicSobolevKernel (x y : Set.Ico (0 : ℝ) 1) : ℝ :=
  ∑' m : ℤ, sobolevModeWeight m * Real.cos (2 * Real.pi * (m : ℝ) * ((x : ℝ) - (y : ℝ)))

/-- Definitional unfolding of `periodicSobolevKernel`. -/
theorem periodicSobolevKernel_def (x y : Set.Ico (0 : ℝ) 1) :
    periodicSobolevKernel x y =
      ∑' m : ℤ, sobolevModeWeight m * Real.cos (2 * Real.pi * (m : ℝ) * ((x : ℝ) - (y : ℝ))) := rfl

private lemma summable_sobolevModeWeight_mul_cos (u : ℝ) :
    Summable fun m : ℤ ↦ sobolevModeWeight m * Real.cos (2 * Real.pi * (m : ℝ) * u) :=
  Summable.of_norm_bounded summable_sobolevModeWeight fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sobolevModeWeight_nonneg m)]
    exact mul_le_of_le_one_right (sobolevModeWeight_nonneg m) (Real.abs_cos_le_one _)

private lemma summable_sobolevModeWeight_mul_exp (u : ℝ) :
    Summable fun m : ℤ ↦
      (sobolevModeWeight m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) * (u : ℂ))
    := by
  refine Summable.of_norm_bounded summable_sobolevModeWeight fun m ↦ ?_
  rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) * (u : ℂ) =
      ((2 * Real.pi * (m : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sobolevModeWeight_nonneg m)]

/-- Complex Fourier series representation of the periodic Sobolev kernel:
$(k(x, y) : \mathbb{C}) = \sum_{m \in \mathbb{Z}} a_m e^{2\pi i m (x - y)}$. -/
theorem periodicSobolevKernel_eq_complex_tsum (x y : Set.Ico (0 : ℝ) 1) :
    (periodicSobolevKernel x y : ℂ) =
      ∑' m : ℤ, (sobolevModeWeight m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * ((x : ℝ) - (y : ℝ))) := by
  set u : ℝ := (x : ℝ) - (y : ℝ)
  set F : ℤ → ℂ := fun m ↦
    (sobolevModeWeight m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) * (u : ℂ))
  have hF : Summable F := summable_sobolevModeWeight_mul_exp u
  have hFneg : Summable fun m : ℤ ↦ F (-m) := hF.comp_injective neg_injective
  have hpair (m : ℤ) : F m + F (-m) =
      2 * ((sobolevModeWeight m * Real.cos (2 * Real.pi * (m : ℝ) * u) : ℝ) : ℂ) := by
    dsimp only [F]; rw [sobolevModeWeight_neg, Int.cast_neg]
    set θ : ℝ := 2 * Real.pi * (m : ℝ) * u
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) * (u : ℂ) = (θ : ℂ) * Complex.I by
          dsimp only [θ]; push_cast; ring,
        show 2 * (Real.pi : ℂ) * Complex.I * ((-(m : ℝ) : ℝ) : ℂ) * (u : ℂ) =
          -((θ : ℂ) * Complex.I) by dsimp only [θ]; push_cast; ring, ← mul_add]
    have hcos_eq : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
        2 * ((Real.cos θ : ℝ) : ℂ) := by
      rw [← (Complex.ofReal_cos θ).symm, Complex.cos,
        show -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I by ring]; field_simp
    rw [hcos_eq, Complex.ofReal_mul]; ring
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  have hneg_eq : (∑' m : ℤ, F (-m)) = ∑' m : ℤ, F m := (Equiv.neg ℤ).tsum_eq F
  calc
    2 * (periodicSobolevKernel x y : ℂ)
        = ∑' m : ℤ, (F m + F (-m)) := by
          rw [periodicSobolevKernel_def, Complex.ofReal_tsum, ← tsum_mul_left]
          exact tsum_congr fun m ↦ (hpair m).symm
    _ = 2 * ∑' m : ℤ, F m := by rw [hF.tsum_add hFneg, hneg_eq, two_mul]
    _ = 2 * ∑' m : ℤ, (sobolevModeWeight m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * ((x : ℝ) - (y : ℝ))) :=
        congrArg (2 * ·) (tsum_congr fun m ↦ by dsimp only [F, u]; push_cast; rfl)

/-- Symmetry of the periodic Sobolev kernel: `k x y = k y x`. -/
theorem periodicSobolevKernel_symm (x y : Set.Ico (0 : ℝ) 1) :
    periodicSobolevKernel x y = periodicSobolevKernel y x := by
  rw [periodicSobolevKernel_def, periodicSobolevKernel_def]
  exact tsum_congr fun m ↦ congrArg (sobolevModeWeight m * ·) <| by
    rw [show 2 * Real.pi * (m : ℝ) * ((y : ℝ) - (x : ℝ)) =
      -(2 * Real.pi * (m : ℝ) * ((x : ℝ) - (y : ℝ))) by ring, Real.cos_neg]

@[simp, grind =]
theorem periodicSobolevKernel_self (x : Set.Ico (0 : ℝ) 1) :
    periodicSobolevKernel x x = sobolevFeatureBound ^ 2 := by
  rw [periodicSobolevKernel_def, sobolevFeatureBound_sq]; exact tsum_congr fun m ↦ by simp

/-- Joint continuity of `periodicSobolevKernel` on `Set.Ico (0 : ℝ) 1 × Set.Ico (0 : ℝ) 1` by the
Weierstrass M-test. -/
theorem continuous_periodicSobolevKernel :
    Continuous (Function.uncurry periodicSobolevKernel) := by
  refine continuous_tsum (fun m ↦ by fun_prop) summable_sobolevModeWeight fun m p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sobolevModeWeight_nonneg m)]
  exact mul_le_of_le_one_right (sobolevModeWeight_nonneg m) (Real.abs_cos_le_one _)

/-! ### 3. Real trigonometric orthonormal basis and RKHS isometric realization -/

/-- Unbundled real trigonometric basis functions on $\mathbb{R}$: $u_0(x) = 1$,
$u_m(x) = \sqrt{2}\cos(2\pi m x)$ for $m > 0$, and $u_{-m}(x) = \sqrt{2}\sin(2\pi m x)$ for
$m > 0$. -/
def realTrigFun (m : ℤ) (x : ℝ) : ℝ :=
  if m = 0 then 1
  else if 0 < m then Real.sqrt 2 * Real.cos (2 * Real.pi * (m : ℝ) * x)
  else Real.sqrt 2 * Real.sin (2 * Real.pi * (-m : ℝ) * x)

/-- Definitional unfolding of `realTrigFun`. -/
theorem realTrigFun_def (m : ℤ) (x : ℝ) :
    realTrigFun m x =
      if m = 0 then 1
      else if 0 < m then Real.sqrt 2 * Real.cos (2 * Real.pi * (m : ℝ) * x)
      else Real.sqrt 2 * Real.sin (2 * Real.pi * (-m : ℝ) * x) := rfl

@[simp, grind =]
theorem realTrigFun_zero (x : ℝ) : realTrigFun 0 x = 1 := by simp [realTrigFun]

/-- Evaluation of `realTrigFun m` for positive mode index $m > 0$. -/
theorem realTrigFun_of_pos {m : ℤ} (hm : 0 < m) (x : ℝ) :
    realTrigFun m x = Real.sqrt 2 * Real.cos (2 * Real.pi * (m : ℝ) * x) := by
  simp [realTrigFun, hm.ne', hm]

/-- Evaluation of `realTrigFun (-m)` for positive mode index $m > 0$. -/
theorem realTrigFun_neg_of_pos {m : ℤ} (hm : 0 < m) (x : ℝ) :
    realTrigFun (-m) x = Real.sqrt 2 * Real.sin (2 * Real.pi * (m : ℝ) * x) := by
  unfold realTrigFun
  rw [ite_eq_right (neg_ne_zero.mpr hm.ne'), ite_eq_right (not_lt.mpr (neg_nonpos.mpr hm.le)),
    Int.cast_neg, neg_neg]

/-- Continuity of `realTrigFun m` on `ℝ`. -/
theorem continuous_realTrigFun (m : ℤ) : Continuous (realTrigFun m) := by
  unfold realTrigFun; split_ifs <;> fun_prop

private lemma abs_realTrigFun_le (m : ℤ) (x : ℝ) : |realTrigFun m x| ≤ Real.sqrt 2 := by
  unfold realTrigFun
  split_ifs
  · rw [abs_one]; exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

/-- Square-summability of the weighted real trigonometric sequence at $x \in [0, 1)$. -/
theorem sobolevSeqMemℓp (x : Set.Ico (0 : ℝ) 1) :
    Memℓp (fun m : ℤ ↦ Real.sqrt (sobolevModeWeight m) * realTrigFun m (x : ℝ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
  refine Summable.of_nonneg_of_le (fun m ↦ sq_nonneg _)
    (fun m ↦ ?_) (summable_sobolevModeWeight.mul_left 2)
  rw [abs_mul, mul_pow, sq_abs, Real.sq_sqrt (sobolevModeWeight_nonneg m)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_realTrigFun_le m _) 2)
    (sobolevModeWeight_nonneg m)).trans_eq (by rw [Real.sq_sqrt (by norm_num)]; ring)

/-- Weighted real trigonometric feature map into $\ell^2(\mathbb{Z}, \mathbb{R})$. -/
def sobolevSeqFeature (x : Set.Ico (0 : ℝ) 1) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  ⟨fun m : ℤ ↦ Real.sqrt (sobolevModeWeight m) * realTrigFun m (x : ℝ), sobolevSeqMemℓp x⟩

/-- Definitional coordinate formula for `sobolevSeqFeature`. -/
@[simp, grind =]
theorem sobolevSeqFeature_apply (x : Set.Ico (0 : ℝ) 1) (m : ℤ) :
    sobolevSeqFeature x m = Real.sqrt (sobolevModeWeight m) * realTrigFun m (x : ℝ) :=
  rfl

/-- Inner product of `sobolevSeqFeature` values recovers `periodicSobolevKernel`. -/
theorem inner_sobolevSeqFeature (x y : Set.Ico (0 : ℝ) 1) :
    ⟪sobolevSeqFeature x, sobolevSeqFeature y⟫_ℝ = periodicSobolevKernel x y := by
  rw [lp.inner_eq_tsum, periodicSobolevKernel_def]
  set f : ℤ → ℝ := fun m ↦ ⟪sobolevSeqFeature x m, sobolevSeqFeature y m⟫_ℝ
  set g : ℤ → ℝ := fun m ↦
    sobolevModeWeight m * Real.cos (2 * Real.pi * (m : ℝ) * ((x : ℝ) - (y : ℝ)))
  have hf : Summable f := lp.summable_inner (sobolevSeqFeature x) (sobolevSeqFeature y)
  have hg : Summable g := summable_sobolevModeWeight_mul_cos ((x : ℝ) - (y : ℝ))
  rw [tsum_int_eq_zero_add_tsum_pnat hf, tsum_int_eq_zero_add_tsum_pnat hg, add_assoc, add_assoc]
  congr 1
  · simp [f, g, sobolevSeqFeature]
  · have hpf : Summable fun m : ℕ+ ↦ f m :=
      summable_pnat_iff_summable_nat.mpr (summable_int_iff_summable_nat_and_neg.mp hf).1
    have hnf : Summable fun m : ℕ+ ↦ f (-m) :=
      summable_pnat_iff_summable_nat.mpr (summable_int_iff_summable_nat_and_neg.mp hf).2
    have hpg : Summable fun m : ℕ+ ↦ g m :=
      summable_pnat_iff_summable_nat.mpr (summable_int_iff_summable_nat_and_neg.mp hg).1
    have hng : Summable fun m : ℕ+ ↦ g (-m) :=
      summable_pnat_iff_summable_nat.mpr (summable_int_iff_summable_nat_and_neg.mp hg).2
    rw [← hpf.tsum_add hnf, ← hpg.tsum_add hng]
    refine tsum_congr fun m : ℕ+ ↦ ?_
    have hm : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr m.pos
    dsimp only [f, g, sobolevSeqFeature]
    rw [realTrigFun_of_pos hm, realTrigFun_of_pos hm, realTrigFun_neg_of_pos hm,
      realTrigFun_neg_of_pos hm, sobolevModeWeight_neg]
    simp only [RCLike.inner_apply, conj_trivial]
    have hsq := Real.mul_self_sqrt (sobolevModeWeight_nonneg (m : ℤ))
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hcos := Real.cos_sub (2 * Real.pi * ((m : ℕ) : ℝ) * (x : ℝ))
      (2 * Real.pi * ((m : ℕ) : ℝ) * (y : ℝ))
    rw [show 2 * Real.pi * ((m : ℕ) : ℝ) * (x : ℝ) - 2 * Real.pi * ((m : ℕ) : ℝ) * (y : ℝ) =
          2 * Real.pi * ((m : ℕ) : ℝ) * ((x : ℝ) - (y : ℝ)) by ring] at hcos
    push_cast
    rw [show 2 * Real.pi * -((m : ℕ) : ℝ) * ((x : ℝ) - (y : ℝ)) =
          -(2 * Real.pi * ((m : ℕ) : ℝ) * ((x : ℝ) - (y : ℝ))) by ring, Real.cos_neg]
    linear_combination
      (Real.sqrt 2 * Real.sqrt 2 *
        (Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ)) *
          Real.cos (2 * Real.pi * (m : ℝ) * (y : ℝ)) +
         Real.sin (2 * Real.pi * (m : ℝ) * (x : ℝ)) *
          Real.sin (2 * Real.pi * (m : ℝ) * (y : ℝ)))) * hsq +
      (sobolevModeWeight (m : ℤ) *
        (Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ)) *
          Real.cos (2 * Real.pi * (m : ℝ) * (y : ℝ)) +
         Real.sin (2 * Real.pi * (m : ℝ) * (x : ℝ)) *
          Real.sin (2 * Real.pi * (m : ℝ) * (y : ℝ)))) * hsq2 -
      (2 * sobolevModeWeight (m : ℤ)) * hcos

/-- Positive semidefiniteness of `periodicSobolevKernel` on `Set.Ico (0 : ℝ) 1`. -/
theorem posSemidef_periodicSobolevKernel : Matrix.PosSemidef periodicSobolevKernel :=
  TauCeti.posSemidef_of_inner_eq inner_sobolevSeqFeature

/-- Canonical periodic Sobolev reproducing kernel Hilbert space realized as the Kolmogorov space of
`periodicSobolevKernel`. -/
abbrev PeriodicSobolevRKHS : Type :=
  posSemidef_periodicSobolevKernel.KolmogorovSpace

/-- Canonical real RKHS structure on `PeriodicSobolevRKHS`. -/
instance instRKHSPeriodicSobolevRKHS :
    RKHS ℝ PeriodicSobolevRKHS (Set.Ico (0 : ℝ) 1) ℝ :=
  posSemidef_periodicSobolevKernel.rkhs

/-- The scalar reproducing kernel of `PeriodicSobolevRKHS` equals `periodicSobolevKernel`. -/
theorem kernel_periodicSobolevRKHS_one (x y : Set.Ico (0 : ℝ) 1) :
    RKHS.kernel PeriodicSobolevRKHS x y 1 = periodicSobolevKernel x y :=
  posSemidef_periodicSobolevKernel.rkhs_kernel_one x y

/-- `PeriodicSobolevRKHS` has a scalar-times-identity kernel `periodicSobolevKernel`. -/
theorem isScalarIdKernel_periodicSobolevRKHS :
    RKHS.IsScalarIdKernel PeriodicSobolevRKHS periodicSobolevKernel := by
  rw [RKHS.isScalarIdKernel_iff]
  intro x y
  ext
  simp

/-- Canonical feature map $\phi(x) = k(x, \cdot)$ into `PeriodicSobolevRKHS`. -/
def periodicSobolevFeature (x : Set.Ico (0 : ℝ) 1) : PeriodicSobolevRKHS :=
  RKHS.kerFun PeriodicSobolevRKHS x 1

/-- Definitional unfolding of `periodicSobolevFeature`. -/
theorem periodicSobolevFeature_def (x : Set.Ico (0 : ℝ) 1) :
    periodicSobolevFeature x = RKHS.kerFun PeriodicSobolevRKHS x 1 :=
  rfl

/-- `periodicSobolevFeature` coincides with the Kolmogorov feature map of
`posSemidef_periodicSobolevKernel`. -/
theorem periodicSobolevFeature_eq_kolmogorovFeature (x : Set.Ico (0 : ℝ) 1) :
    periodicSobolevFeature x = posSemidef_periodicSobolevKernel.kolmogorovFeature x :=
  posSemidef_periodicSobolevKernel.rkhs_kerFun_one x

/-- Reproducing inner-product identity for `periodicSobolevFeature`. -/
theorem inner_periodicSobolevFeature (x y : Set.Ico (0 : ℝ) 1) :
    ⟪periodicSobolevFeature x, periodicSobolevFeature y⟫_ℝ = periodicSobolevKernel x y := by
  rw [periodicSobolevFeature_eq_kolmogorovFeature, periodicSobolevFeature_eq_kolmogorovFeature,
    posSemidef_periodicSobolevKernel.inner_kolmogorovFeature]

@[simp, grind =]
theorem inner_periodicSobolevFeature_right (h : PeriodicSobolevRKHS) (x : Set.Ico (0 : ℝ) 1) :
    ⟪h, periodicSobolevFeature x⟫_ℝ = h x := by
  rw [real_inner_comm]
  simp [periodicSobolevFeature_def]

@[simp, grind =]
theorem inner_periodicSobolevFeature_left (x : Set.Ico (0 : ℝ) 1) (h : PeriodicSobolevRKHS) :
    ⟪periodicSobolevFeature x, h⟫_ℝ = h x := by
  simp [periodicSobolevFeature_def]

/-- Continuity of the canonical feature map `periodicSobolevFeature`. -/
theorem continuous_periodicSobolevFeature : Continuous periodicSobolevFeature := by
  rw [funext periodicSobolevFeature_eq_kolmogorovFeature]
  exact posSemidef_periodicSobolevKernel.continuous_kolmogorovFeature
    continuous_periodicSobolevKernel

/-- Constant-norm identity $\|\phi(x)\|_{\mathcal{H}} = \kappa$ for every $x \in [0, 1)$. -/
@[simp, grind =]
theorem norm_periodicSobolevFeature (x : Set.Ico (0 : ℝ) 1) :
    ‖periodicSobolevFeature x‖ = sobolevFeatureBound := by
  have hsq : ‖periodicSobolevFeature x‖ ^ 2 = sobolevFeatureBound ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_periodicSobolevFeature, periodicSobolevKernel_self]
  exact (sq_eq_sq₀ (norm_nonneg _) sobolevFeatureBound_nonneg).mp hsq

private lemma integral_zero_one_cos_two_pi_int (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * x)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hc : 2 * Real.pi * (k : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hfun : (fun x : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * x)) =
        fun x ↦ Real.cos ((2 * Real.pi * (k : ℝ)) * x) := rfl
    rw [hfun, intervalIntegral.integral_comp_mul_left _ hc, integral_cos, mul_zero, mul_one,
      Real.sin_zero, sub_zero]
    have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = Real.sin ((2 * k : ℤ) * Real.pi) := by
      push_cast; ring_nf
    rw [hsin, Real.sin_int_mul_pi, smul_zero]

private lemma integral_zero_one_sin_two_pi_int (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * x)) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hc : 2 * Real.pi * (k : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hfun : (fun x : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * x)) =
        fun x ↦ Real.sin ((2 * Real.pi * (k : ℝ)) * x) := rfl
    rw [hfun, intervalIntegral.integral_comp_mul_left _ hc, integral_sin, mul_zero, mul_one,
      Real.cos_zero]
    have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = Real.cos ((k : ℤ) * (2 * Real.pi)) := by
      ring_nf
    rw [hcos, Real.cos_int_mul_two_pi, sub_self, smul_zero]

/-- Interval-integral orthonormality identity $\int_0^1 u_m(x) u_n(x)\,dx = \delta_{m, n}$ for
`realTrigFun`. -/
theorem integral_realTrigFun_mul (m n : ℤ) :
    (∫ x in (0 : ℝ)..1, realTrigFun m x * realTrigFun n x) = if m = n then 1 else 0 := by
  wlog hle : m ≤ n generalizing m n
  · rw [show (fun x : ℝ ↦ realTrigFun m x * realTrigFun n x) =
        fun x ↦ realTrigFun n x * realTrigFun m x by ext x; ring, this n m (le_of_not_ge hle)]
    by_cases h1 : m = n <;> simp [h1, eq_comm]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hm' : 0 < -m := neg_pos.mpr hm; have hn' : 0 < -n := neg_pos.mpr hn
      have hfun : (fun x : ℝ ↦ realTrigFun m x * realTrigFun n x) =
          fun x ↦ Real.cos (2 * Real.pi * ((-m - -n : ℤ) : ℝ) * x) -
            Real.cos (2 * Real.pi * ((-m + -n : ℤ) : ℝ) * x) := by
        ext x
        have h1 := realTrigFun_neg_of_pos hm' x; have h2 := realTrigFun_neg_of_pos hn' x
        rw [neg_neg] at h1 h2; rw [h1, h2]
        have hprod := Real.two_mul_sin_mul_sin
          (2 * Real.pi * ((-m : ℤ) : ℝ) * x) (2 * Real.pi * ((-n : ℤ) : ℝ) * x)
        push_cast at hprod ⊢
        rw [show 2 * Real.pi * -(m : ℝ) * x - 2 * Real.pi * -(n : ℝ) * x =
              2 * Real.pi * (-(m : ℝ) - -(n : ℝ)) * x by ring,
            show 2 * Real.pi * -(m : ℝ) * x + 2 * Real.pi * -(n : ℝ) * x =
              2 * Real.pi * (-(m : ℝ) + -(n : ℝ)) * x by ring] at hprod
        linear_combination (Real.sin (2 * Real.pi * -(m : ℝ) * x) *
          Real.sin (2 * Real.pi * -(n : ℝ) * x)) * hsq2 + hprod
      have h1 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((-m - -n : ℤ) : ℝ) * x))
          volume 0 1 := (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((-m + -n : ℤ) : ℝ) * x))
          volume 0 1 := (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 1
      rw [hfun, intervalIntegral.integral_sub h1 h2, integral_zero_one_cos_two_pi_int,
        integral_zero_one_cos_two_pi_int, ite_eq_right (by omega : -m + -n ≠ 0), sub_zero]
      split_ifs with hsub hmn
      · rfl
      · exact (hmn (by omega)).elim
      · exact (hsub (by omega)).elim
      · rfl
    · have hm' : 0 < -m := neg_pos.mpr hm
      have hfun : (fun x : ℝ ↦ realTrigFun m x * realTrigFun 0 x) =
          fun x ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * ((-m : ℤ) : ℝ) * x) := by
        ext x; have h1 := realTrigFun_neg_of_pos hm' x; rw [neg_neg] at h1; simp [h1]
      rw [hfun, intervalIntegral.integral_const_mul, integral_zero_one_sin_two_pi_int, mul_zero,
        ite_eq_right hm.ne]
    · have hm' : 0 < -m := neg_pos.mpr hm
      have hfun : (fun x : ℝ ↦ realTrigFun m x * realTrigFun n x) =
          fun x ↦ Real.sin (2 * Real.pi * ((-m + n : ℤ) : ℝ) * x) +
            Real.sin (2 * Real.pi * ((-m - n : ℤ) : ℝ) * x) := by
        ext x
        have h1 := realTrigFun_neg_of_pos hm' x; rw [neg_neg] at h1
        rw [h1, realTrigFun_of_pos hn x]
        have hprod := Real.two_mul_sin_mul_cos
          (2 * Real.pi * ((-m : ℤ) : ℝ) * x) (2 * Real.pi * (n : ℝ) * x)
        push_cast at hprod ⊢
        rw [show 2 * Real.pi * -(m : ℝ) * x + 2 * Real.pi * (n : ℝ) * x =
              2 * Real.pi * (-(m : ℝ) + (n : ℝ)) * x by ring,
            show 2 * Real.pi * -(m : ℝ) * x - 2 * Real.pi * (n : ℝ) * x =
              2 * Real.pi * (-(m : ℝ) - (n : ℝ)) * x by ring] at hprod
        linear_combination (Real.sin (2 * Real.pi * -(m : ℝ) * x) *
          Real.cos (2 * Real.pi * (n : ℝ) * x)) * hsq2 + hprod
      have h1 : IntervalIntegrable (fun x : ℝ ↦ Real.sin (2 * Real.pi * ((-m + n : ℤ) : ℝ) * x))
          volume 0 1 := (Real.continuous_sin.comp (by fun_prop)).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun x : ℝ ↦ Real.sin (2 * Real.pi * ((-m - n : ℤ) : ℝ) * x))
          volume 0 1 := (Real.continuous_sin.comp (by fun_prop)).intervalIntegrable 0 1
      rw [hfun, intervalIntegral.integral_add h1 h2, integral_zero_one_sin_two_pi_int,
        integral_zero_one_sin_two_pi_int, add_zero, ite_eq_right (by omega)]
  · rcases eq_or_lt_of_le hle with rfl | hn
    · simp
    · have hfun : (fun x : ℝ ↦ realTrigFun 0 x * realTrigFun n x) =
          fun x ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * (n : ℝ) * x) := by
        ext x; simp [realTrigFun_of_pos hn x]
      rw [hfun, intervalIntegral.integral_const_mul, integral_zero_one_cos_two_pi_int,
        ite_eq_right hn.ne', mul_zero, ite_eq_right hn.ne]
  · have hn : 0 < n := hm.trans_le hle
    have hfun : (fun x : ℝ ↦ realTrigFun m x * realTrigFun n x) =
        fun x ↦ Real.cos (2 * Real.pi * ((m - n : ℤ) : ℝ) * x) +
          Real.cos (2 * Real.pi * ((m + n : ℤ) : ℝ) * x) := by
      ext x
      rw [realTrigFun_of_pos hm x, realTrigFun_of_pos hn x]
      have hprod := Real.two_mul_cos_mul_cos
        (2 * Real.pi * (m : ℝ) * x) (2 * Real.pi * (n : ℝ) * x)
      push_cast
      rw [show 2 * Real.pi * (m : ℝ) * x - 2 * Real.pi * (n : ℝ) * x =
            2 * Real.pi * ((m : ℝ) - (n : ℝ)) * x by ring,
          show 2 * Real.pi * (m : ℝ) * x + 2 * Real.pi * (n : ℝ) * x =
            2 * Real.pi * ((m : ℝ) + (n : ℝ)) * x by ring] at hprod
      linear_combination (Real.cos (2 * Real.pi * (m : ℝ) * x) *
        Real.cos (2 * Real.pi * (n : ℝ) * x)) * hsq2 + hprod
    have h1 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((m - n : ℤ) : ℝ) * x))
        volume 0 1 := (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((m + n : ℤ) : ℝ) * x))
        volume 0 1 := (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_add h1 h2, integral_zero_one_cos_two_pi_int,
      integral_zero_one_cos_two_pi_int, ite_eq_right (by omega : m + n ≠ 0), add_zero]
    split_ifs with hsub hmn
    · rfl
    · exact (hmn (by omega)).elim
    · exact (hsub (by omega)).elim
    · rfl

/-- $L^2([0, 1))$-integrability of `realTrigFun m`. -/
theorem memLp_realTrigFun (m : ℤ) :
    MemLp (fun x : Set.Ico (0 : ℝ) 1 ↦ realTrigFun m (x : ℝ)) 2
      (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
  MemLp.of_bound ((continuous_realTrigFun m).comp continuous_subtype_val).aestronglyMeasurable
    (Real.sqrt 2) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_realTrigFun_le m (x : ℝ))

/-- Bundled $L^2([0, 1))$ element associated with `realTrigFun m`. -/
def realTrigLp (m : ℤ) : Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
  (memLp_realTrigFun m).toLp (fun x : Set.Ico (0 : ℝ) 1 ↦ realTrigFun m (x : ℝ))

/-- Definitional unfolding of `realTrigLp`. -/
theorem realTrigLp_def (m : ℤ) :
    realTrigLp m = (memLp_realTrigFun m).toLp (fun x : Set.Ico (0 : ℝ) 1 ↦ realTrigFun m (x : ℝ)) :=
  rfl

/-- Orthonormality of `realTrigLp` in $L^2([0, 1))$. -/
theorem orthonormal_realTrigLp : Orthonormal ℝ realTrigLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hae :
      (fun x : Set.Ico (0 : ℝ) 1 ↦ ⟪(realTrigLp m : Set.Ico (0 : ℝ) 1 → ℝ) x,
        (realTrigLp n : Set.Ico (0 : ℝ) 1 → ℝ) x⟫_ℝ) =ᵐ[volume]
        fun x : Set.Ico (0 : ℝ) 1 ↦ realTrigFun m (x : ℝ) * realTrigFun n (x : ℝ) := by
    filter_upwards [(memLp_realTrigFun m).coeFn_toLp, (memLp_realTrigFun n).coeFn_toLp]
      with x hxm hxn
    have hxm' : (realTrigLp m : Set.Ico (0 : ℝ) 1 → ℝ) x = realTrigFun m (x : ℝ) := hxm
    have hxn' : (realTrigLp n : Set.Ico (0 : ℝ) 1 → ℝ) x = realTrigFun n (x : ℝ) := hxn
    rw [hxm', hxn', RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_icoZeroOne_eq_intervalIntegral
    (fun t ↦ realTrigFun m t * realTrigFun n t), integral_realTrigFun_mul]

/-- Completeness of the span of `realTrigLp` in $L^2([0, 1))$ via pullback to `fourierBasis` on
`UnitAddCircle`. -/
theorem orthogonal_span_realTrigLp_eq_bot :
    (Submodule.span ℝ (Set.range realTrigLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hf_int : Integrable f (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
    (Lp.memLp f).integrable one_le_two
  have hint_trig (m : ℤ) :
      (∫ x : Set.Ico (0 : ℝ) 1, realTrigFun m (x : ℝ) * f x ∂volume) = 0 := by
    have h0 := (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨m, rfl⟩)
    rw [L2.inner_def] at h0
    refine (integral_congr_ae ?_).trans h0
    filter_upwards [(memLp_realTrigFun m).coeFn_toLp] with x hx
    have hx' : (realTrigLp m : Set.Ico (0 : ℝ) 1 → ℝ) x = realTrigFun m (x : ℝ) := hx
    rw [hx', RCLike.inner_apply, conj_trivial, mul_comm]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hint_cos (m : ℤ) :
      (∫ x : Set.Ico (0 : ℝ) 1, Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ)) * f x ∂volume) = 0 := by
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have h := hint_trig (-m)
      rw [show (fun x : Set.Ico (0 : ℝ) 1 ↦ realTrigFun (-m) (x : ℝ) * f x) =
          fun x : Set.Ico (0 : ℝ) 1 ↦
            Real.sqrt 2 * (Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ)) * f x) by
        ext x; rw [realTrigFun_of_pos (neg_pos.mpr hm), Int.cast_neg,
          show 2 * Real.pi * -(m : ℝ) * (x : ℝ) = -(2 * Real.pi * (m : ℝ) * (x : ℝ)) by ring,
          Real.cos_neg, mul_assoc], integral_const_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hsq2_ne
    · simpa using hint_trig 0
    · have h := hint_trig m
      rw [show (fun x : Set.Ico (0 : ℝ) 1 ↦ realTrigFun m (x : ℝ) * f x) =
          fun x : Set.Ico (0 : ℝ) 1 ↦
            Real.sqrt 2 * (Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ)) * f x) by
        ext x; rw [realTrigFun_of_pos hm, mul_assoc], integral_const_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hsq2_ne
  have hint_sin (m : ℤ) :
      (∫ x : Set.Ico (0 : ℝ) 1, Real.sin (2 * Real.pi * (m : ℝ) * (x : ℝ)) * f x ∂volume) = 0 := by
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have h := hint_trig m
      rw [show (fun x : Set.Ico (0 : ℝ) 1 ↦ realTrigFun m (x : ℝ) * f x) =
          fun x : Set.Ico (0 : ℝ) 1 ↦
            -(Real.sqrt 2) * (Real.sin (2 * Real.pi * (m : ℝ) * (x : ℝ)) * f x) by
        ext x; have h1 := realTrigFun_neg_of_pos (neg_pos.mpr hm) (x : ℝ)
        rw [neg_neg, Int.cast_neg] at h1
        rw [h1, show 2 * Real.pi * -(m : ℝ) * (x : ℝ) =
            -(2 * Real.pi * (m : ℝ) * (x : ℝ)) by ring, Real.sin_neg]; ring,
        integral_const_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hsq2_ne)
    · simp
    · have h := hint_trig (-m)
      rw [show (fun x : Set.Ico (0 : ℝ) 1 ↦ realTrigFun (-m) (x : ℝ) * f x) =
          fun x : Set.Ico (0 : ℝ) 1 ↦
            Real.sqrt 2 * (Real.sin (2 * Real.pi * (m : ℝ) * (x : ℝ)) * f x) by
        ext x; rw [realTrigFun_neg_of_pos hm, mul_assoc], integral_const_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hsq2_ne
  have hhaar : (@AddCircle.haarAddCircle 1 _ : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hmp : MeasurePreserving unitAddCircleEquivIcoZeroOne
      (@AddCircle.haarAddCircle 1 _) (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
    hhaar ▸ measurePreserving_unitAddCircleEquivIcoZeroOne
  have hg_mem : MemLp (fun θ : UnitAddCircle ↦ ((f (unitAddCircleEquivIcoZeroOne θ) : ℝ) : ℂ)) 2
      (@AddCircle.haarAddCircle 1 _) := ((Lp.memLp f).ofReal).comp_measurePreserving hmp
  let gLp : Lp ℂ 2 (@AddCircle.haarAddCircle 1 _) :=
    hg_mem.toLp (fun θ : UnitAddCircle ↦ ((f (unitAddCircleEquivIcoZeroOne θ) : ℝ) : ℂ))
  have hg_repr : (@fourierBasis 1 _).repr gLp = 0 := by
    ext m
    rw [lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, L2.inner_def]
    have hae : (fun θ : UnitAddCircle ↦
        ⟪((@fourierBasis 1 _ m : Lp ℂ 2 _) : UnitAddCircle → ℂ) θ, gLp θ⟫_ℂ) =ᵐ[
          @AddCircle.haarAddCircle 1 _]
        fun θ ↦ starRingEnd ℂ (fourier m θ) * ((f (unitAddCircleEquivIcoZeroOne θ) : ℝ) : ℂ) := by
      have hfb : ((@fourierBasis 1 _ m : Lp ℂ 2 _) : UnitAddCircle → ℂ) =ᵐ[
          @AddCircle.haarAddCircle 1 _] fourier m := by
        rw [coe_fourierBasis]; exact coeFn_fourierLp 2 m
      filter_upwards [hfb, hg_mem.coeFn_toLp] with θ h1 h2
      have h2' : (gLp : UnitAddCircle → ℂ) θ = ((f (unitAddCircleEquivIcoZeroOne θ) : ℝ) : ℂ) := h2
      rw [h1, h2', RCLike.inner_apply, mul_comm]
    have hcomp_eq : (fun θ : UnitAddCircle ↦
        starRingEnd ℂ (fourier m θ) * ((f (unitAddCircleEquivIcoZeroOne θ) : ℝ) : ℂ)) =
        (fun x : Set.Ico (0 : ℝ) 1 ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℝ) * (x : ℝ))) * (f x : ℂ)) ∘
          unitAddCircleEquivIcoZeroOne := by
      ext θ; set x := unitAddCircleEquivIcoZeroOne θ
      have hθ : (((x : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle) = θ := by
        have hsymm := unitAddCircleEquivIcoZeroOne.symm_apply_apply θ
        rwa [unitAddCircleEquivIcoZeroOne_symm_apply] at hsymm
      dsimp only [Function.comp_apply]; conv_lhs => rw [← hθ]
      rw [fourier_coe_apply, ← Complex.exp_conj]; congr 2
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_one,
        div_one, ← Complex.ofReal_intCast]
      ring
    rw [integral_congr_ae hae, hcomp_eq, Function.comp_def, hmp.integral_comp'
      (fun x : Set.Ico (0 : ℝ) 1 ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℝ) * (x : ℝ))) * (f x : ℂ))]
    have hexp_split : (fun x : Set.Ico (0 : ℝ) 1 ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℝ) * (x : ℝ))) * (f x : ℂ)) =
        fun x : Set.Ico (0 : ℝ) 1 ↦
          (((Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ)) * f x : ℝ) : ℂ) -
            Complex.I * ((Real.sin (2 * Real.pi * (m : ℝ) * (x : ℝ)) * f x : ℝ) : ℂ)) := by
      ext x; set t : ℝ := 2 * Real.pi * (m : ℝ) * (x : ℝ)
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) * ((x : ℝ) : ℂ)) =
          ((-t : ℝ) : ℂ) * Complex.I by dsimp only [t]; push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hcos_int : Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦
        (((Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ)) * f x : ℝ) : ℂ))) volume :=
      (hf_int.bdd_mul ((Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)).ofReal
    have hsin_int : Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦
        Complex.I * (((Real.sin (2 * Real.pi * (m : ℝ) * (x : ℝ)) * f x : ℝ) : ℂ))) volume :=
      ((hf_int.bdd_mul ((Real.continuous_sin.comp (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)).ofReal).const_mul Complex.I
    rw [hexp_split, integral_sub hcos_int hsin_int, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal, hint_cos m, hint_sin m]; simp
  have hg_zero : gLp = 0 := (@fourierBasis 1 _).repr.injective (by simpa using hg_repr)
  have hg_ae : ∀ᵐ θ ∂(@AddCircle.haarAddCircle 1 _),
      ((f (unitAddCircleEquivIcoZeroOne θ) : ℝ) : ℂ) = 0 := by
    filter_upwards [hg_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (@AddCircle.haarAddCircle 1 _)]
      with θ h1 h2
    have h1' : (gLp : UnitAddCircle → ℂ) θ = ((f (unitAddCircleEquivIcoZeroOne θ) : ℝ) : ℂ) := h1
    rw [← h1', hg_zero, h2, Pi.zero_apply]
  have hfae : (∀ᵐ x ∂(Measure.map unitAddCircleEquivIcoZeroOne (@AddCircle.haarAddCircle 1 _)),
      (f x : ℝ) = 0) := by
    rw [unitAddCircleEquivIcoZeroOne.measurableEmbedding.ae_map_iff]
    filter_upwards [hg_ae] with θ hθ using Complex.ofReal_eq_zero.mp hθ
  rw [hmp.map_eq] at hfae
  have hf_ae : (f : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume] 0 := hfae
  exact Lp.ext_iff.mpr (hf_ae.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- Real trigonometric orthonormal `HilbertBasis` of `Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1))`
mapping `0 ↦ 1`, `m ↦ √2 cos(2π m x)`, and `-m ↦ √2 sin(2π m x)` for `m ≥ 1`. -/
def realTrigBasis : HilbertBasis ℤ ℝ (Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_realTrigLp orthogonal_span_realTrigLp_eq_bot

/-- Definitional unfolding of `realTrigBasis`. -/
theorem realTrigBasis_def :
    realTrigBasis =
      HilbertBasis.mkOfOrthogonalEqBot orthonormal_realTrigLp orthogonal_span_realTrigLp_eq_bot :=
  rfl

/-- Almost-everywhere pointwise formula for `realTrigBasis m`. -/
theorem coeFn_realTrigBasis (m : ℤ) :
    (realTrigBasis m : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume]
      fun x : Set.Ico (0 : ℝ) 1 ↦ realTrigFun m (x : ℝ) := by
  have h : realTrigBasis m = realTrigLp m := by
    rw [realTrigBasis]
    exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_realTrigLp
      orthogonal_span_realTrigLp_eq_bot) m
  rw [h]
  exact (memLp_realTrigFun m).coeFn_toLp

/-- Almost-everywhere evaluation of `realTrigBasis 0` as the constant function `1`. -/
theorem coeFn_realTrigBasis_zero :
    (realTrigBasis 0 : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
  filter_upwards [coeFn_realTrigBasis 0] with x hx
  simpa using hx

/-- Almost-everywhere evaluation of `realTrigBasis m` for $m > 0$. -/
theorem coeFn_realTrigBasis_pos {m : ℤ} (hm : 0 < m) :
    (realTrigBasis m : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume]
      fun x : Set.Ico (0 : ℝ) 1 ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ)) := by
  filter_upwards [coeFn_realTrigBasis m] with x hx
  rw [hx, realTrigFun_of_pos hm]

/-- Almost-everywhere evaluation of `realTrigBasis (-m)` for $m > 0$. -/
theorem coeFn_realTrigBasis_neg {m : ℤ} (hm : 0 < m) :
    (realTrigBasis (-m) : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume]
      fun x : Set.Ico (0 : ℝ) 1 ↦ Real.sqrt 2 * Real.sin (2 * Real.pi * (m : ℝ) * (x : ℝ)) := by
  filter_upwards [coeFn_realTrigBasis (-m)] with x hx
  rw [hx, realTrigFun_neg_of_pos hm]

/-- Density of the linear span of `sobolevSeqFeature` in $\ell^2(\mathbb{Z}, \mathbb{R})$. -/
theorem dense_span_sobolevSeqFeature :
    (Submodule.span ℝ (Set.range sobolevSeqFeature)).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.orthogonal_eq_top_iff,
    Submodule.eq_bot_iff]
  intro c hc
  set G : Set.Ico (0 : ℝ) 1 → ℝ := fun x ↦
    ∑' m : ℤ, c m * Real.sqrt (sobolevModeWeight m) * realTrigFun m (x : ℝ)
  have hG_eq_zero (x : Set.Ico (0 : ℝ) 1) : G x = 0 := by
    have h := (Submodule.mem_orthogonal _ _).mp hc _ (Submodule.subset_span ⟨x, rfl⟩)
    rw [lp.inner_eq_tsum] at h
    simpa only [G, sobolevSeqFeature, RCLike.inner_apply, conj_trivial, mul_comm (c _), mul_assoc]
      using h
  have hc_sq : Summable fun m : ℤ ↦ |c m| ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs] using
      c.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  set M : ℤ → ℝ := fun m ↦ Real.sqrt 2 / 2 * (|c m| ^ 2 + sobolevModeWeight m)
  have hM_nonneg (m : ℤ) : 0 ≤ M m :=
    mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sobolevModeWeight_nonneg m))
  have hM_sum : Summable M := (hc_sq.add summable_sobolevModeWeight).mul_left (Real.sqrt 2 / 2)
  have hterm_le (m n : ℤ) (x : Set.Ico (0 : ℝ) 1) :
      |c m * Real.sqrt (sobolevModeWeight m) * realTrigFun m (x : ℝ) * realTrigFun n (x : ℝ)| ≤
        Real.sqrt 2 * M m := by
    have hamgm : |c m| * Real.sqrt (sobolevModeWeight m) ≤ (|c m| ^ 2 + sobolevModeWeight m) / 2 :=
      by linarith [sq_nonneg (|c m| - Real.sqrt (sobolevModeWeight m)),
          Real.sq_sqrt (sobolevModeWeight_nonneg m)]
    have hnn : 0 ≤ (|c m| ^ 2 + sobolevModeWeight m) / 2 :=
      div_nonneg (add_nonneg (sq_nonneg _) (sobolevModeWeight_nonneg m)) zero_le_two
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h12 := mul_le_mul hamgm (abs_realTrigFun_le m (x : ℝ)) (abs_nonneg _) hnn
    exact (mul_le_mul h12 (abs_realTrigFun_le n (x : ℝ)) (abs_nonneg _)
      (mul_nonneg hnn (Real.sqrt_nonneg 2))).trans_eq (by dsimp only [M]; ring)
  ext n
  rw [lp.coeFn_zero, Pi.zero_apply]
  have hint_zero : (∫ x : Set.Ico (0 : ℝ) 1, G x * realTrigFun n (x : ℝ) ∂volume) = 0 := by
    simp [hG_eq_zero]
  have hG_mul (x : Set.Ico (0 : ℝ) 1) : G x * realTrigFun n (x : ℝ) =
      ∑' m : ℤ, c m * Real.sqrt (sobolevModeWeight m) * realTrigFun m (x : ℝ) *
        realTrigFun n (x : ℝ) := by dsimp only [G]; rw [← tsum_mul_right]
  have hint_swap :
      (∫ x : Set.Ico (0 : ℝ) 1, (∑' m : ℤ, c m * Real.sqrt (sobolevModeWeight m) *
        realTrigFun m (x : ℝ) * realTrigFun n (x : ℝ)) ∂volume) =
      ∑' m : ℤ, ∫ x : Set.Ico (0 : ℝ) 1, c m * Real.sqrt (sobolevModeWeight m) *
        realTrigFun m (x : ℝ) * realTrigFun n (x : ℝ) ∂volume := by
    refine integral_tsum (fun m ↦ (((continuous_realTrigFun m).comp continuous_subtype_val
      |>.const_mul _).mul ((continuous_realTrigFun n).comp
        continuous_subtype_val)).aestronglyMeasurable) ?_
    refine ne_of_lt (lt_of_le_of_lt
      (tsum_le_tsum (g := fun m : ℤ ↦ ENNReal.ofReal (Real.sqrt 2 * M m)) fun m ↦ ?_) ?_)
    · refine (lintegral_mono (g := fun _ : Set.Ico (0 : ℝ) 1 ↦
          ENNReal.ofReal (Real.sqrt 2 * M m)) fun x ↦ ?_).trans_eq (by simp)
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hterm_le m n x)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (Real.sqrt_nonneg 2) (hM_nonneg m))
        (hM_sum.mul_left (Real.sqrt 2))]
      exact ENNReal.ofReal_lt_top
  simp_rw [hG_mul] at hint_zero
  rw [hint_swap] at hint_zero
  have hterm_int (m : ℤ) :
      (∫ x : Set.Ico (0 : ℝ) 1, c m * Real.sqrt (sobolevModeWeight m) * realTrigFun m (x : ℝ) *
        realTrigFun n (x : ℝ) ∂volume) =
        if m = n then c n * Real.sqrt (sobolevModeWeight n) else 0 := by
    have hpull : (fun x : Set.Ico (0 : ℝ) 1 ↦ c m * Real.sqrt (sobolevModeWeight m) *
        realTrigFun m (x : ℝ) * realTrigFun n (x : ℝ)) = fun x : Set.Ico (0 : ℝ) 1 ↦
        (c m * Real.sqrt (sobolevModeWeight m)) *
          (realTrigFun m (x : ℝ) * realTrigFun n (x : ℝ)) := by ext x; ring
    rw [hpull, integral_const_mul, integral_icoZeroOne_eq_intervalIntegral
      (fun t ↦ realTrigFun m t * realTrigFun n t), integral_realTrigFun_mul]
    split_ifs with hmn <;> [subst hmn; skip] <;> ring
  simp_rw [hterm_int] at hint_zero
  rw [tsum_ite_eq] at hint_zero
  exact (mul_eq_zero.mp hint_zero).resolve_right
    (Real.sqrt_ne_zero'.mpr (sobolevModeWeight_pos n))

/-- Canonical linear isometric equivalence between `PeriodicSobolevRKHS` and `ℓ²(ℤ, ℝ)` sending
`periodicSobolevFeature x` to the weighted real trigonometric sequence at `x`. -/
def periodicSobolevRKHSEquivLp : PeriodicSobolevRKHS ≃ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  posSemidef_periodicSobolevKernel.kolmogorovEquiv sobolevSeqFeature inner_sobolevSeqFeature
    dense_span_sobolevSeqFeature

@[simp, grind =]
theorem periodicSobolevRKHSEquivLp_periodicSobolevFeature (x : Set.Ico (0 : ℝ) 1) (m : ℤ) :
    periodicSobolevRKHSEquivLp (periodicSobolevFeature x) m =
      Real.sqrt (sobolevModeWeight m) * realTrigFun m (x : ℝ) := by
  rw [periodicSobolevFeature_eq_kolmogorovFeature]
  exact congrArg (fun u : lp (fun _ : ℤ ↦ ℝ) 2 ↦ u m)
    (posSemidef_periodicSobolevKernel.kolmogorovEquiv_apply sobolevSeqFeature
      inner_sobolevSeqFeature dense_span_sobolevSeqFeature x)

/-- `PeriodicSobolevRKHS` has a second-countable topology. -/
instance instSecondCountableTopologyPeriodicSobolevRKHS :
    SecondCountableTopology PeriodicSobolevRKHS := by
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℝ) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  have hsc : SecondCountableTopology (lp (fun _ : ℤ ↦ ℝ) 2) :=
    UniformSpace.secondCountable_of_separable _
  exact periodicSobolevRKHSEquivLp.toHomeomorph.isInducing.secondCountableTopology

/-- `PeriodicSobolevRKHS` is a separable Hilbert space. -/
theorem separableSpace_periodicSobolevRKHS :
    TopologicalSpace.SeparableSpace PeriodicSobolevRKHS :=
  inferInstance

/-- Scaled real trigonometric `HilbertBasis` of `PeriodicSobolevRKHS`:
`h_0 = 1`, `h_m = √(2 a_m) cos(2π m ·)`, and `h_{-m} = √(2 a_m) sin(2π m ·)` for `m > 0`. -/
def rkhsSobolevBasis : HilbertBasis ℤ ℝ PeriodicSobolevRKHS :=
  HilbertBasis.ofRepr periodicSobolevRKHSEquivLp

/-- Definitional characterization of `rkhsSobolevBasis.repr`. -/
@[simp, grind =]
theorem rkhsSobolevBasis_repr :
    rkhsSobolevBasis.repr = periodicSobolevRKHSEquivLp :=
  rfl

/-- Pointwise evaluation formula for `rkhsSobolevBasis m` at `x ∈ [0, 1)`. -/
theorem rkhsSobolevBasis_apply (m : ℤ) (x : Set.Ico (0 : ℝ) 1) :
    rkhsSobolevBasis m x = Real.sqrt (sobolevModeWeight m) * realTrigFun m (x : ℝ) := by
  rw [← inner_periodicSobolevFeature_right, ← periodicSobolevRKHSEquivLp.inner_map_map,
    ← rkhsSobolevBasis_repr, rkhsSobolevBasis.repr_self, lp.inner_single_left,
    RCLike.inner_apply, conj_trivial, rkhsSobolevBasis_repr,
    periodicSobolevRKHSEquivLp_periodicSobolevFeature, mul_one]

/-- Pointwise evaluation of `rkhsSobolevBasis 0` at `x ∈ [0, 1)`. -/
theorem rkhsSobolevBasis_zero_apply (x : Set.Ico (0 : ℝ) 1) :
    rkhsSobolevBasis 0 x = 1 := by
  rw [rkhsSobolevBasis_apply, sobolevModeWeight_zero, Real.sqrt_one, one_mul, realTrigFun_zero]

/-- Pointwise evaluation of `rkhsSobolevBasis m` for $m > 0$. -/
theorem rkhsSobolevBasis_pos_apply {m : ℤ} (hm : 0 < m) (x : Set.Ico (0 : ℝ) 1) :
    rkhsSobolevBasis m x =
      Real.sqrt (2 * sobolevModeWeight m) * Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ)) := by
  rw [rkhsSobolevBasis_apply, realTrigFun_of_pos hm, ← mul_assoc,
    ← Real.sqrt_mul (sobolevModeWeight_nonneg m), mul_comm (sobolevModeWeight m) 2]

/-- Pointwise evaluation of `rkhsSobolevBasis (-m)` for $m > 0$. -/
theorem rkhsSobolevBasis_neg_apply {m : ℤ} (hm : 0 < m) (x : Set.Ico (0 : ℝ) 1) :
    rkhsSobolevBasis (-m) x =
      Real.sqrt (2 * sobolevModeWeight m) * Real.sin (2 * Real.pi * (m : ℝ) * (x : ℝ)) := by
  rw [rkhsSobolevBasis_apply, sobolevModeWeight_neg, realTrigFun_neg_of_pos hm, ← mul_assoc,
    ← Real.sqrt_mul (sobolevModeWeight_nonneg m), mul_comm (sobolevModeWeight m) 2]

end Papers.arxiv_2610_13916
