module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Verma, Riley Chen, Matthias
   Chung, "Latent Twin Operator", arXiv:2609.35531 (v1), https://arxiv.org/abs/2609.35531.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35531.TorusCalculus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Unbounded-Bandwidth Counterexample to Literal Proposition A.4

This module proves that the literal statement of Proposition A.4 (`prop:quadrature`,
`main.tex:613-619`) of Verma, Chen, and Chung, *Latent Twin Operator* (`arXiv:2609.35531v1`)
fails without a small-bandwidth upper bound $\ell \le \ell_0$ (a hypothesis implicitly invoked in
the paper's proof at `main.tex:657`).

Specifically, on the $1$-dimensional periodic torus $\Omega = \mathbb{R} / 2\pi\mathbb{Z}$ with
the smooth periodic field $u(x) = \cos(x)$ (satisfying $\|D^2 u\| \le 1$ and $\|u\|_\infty \le 1$),
for every candidate constant $C \in \mathbb{R}$, every regularization $\varepsilon \ge 0$, and
every threshold $\Lambda \in \mathbb{R}$, there exist $N = 2k > 0$, a context set $c_{\mathrm{ctx}}$
admitting an equal-volume partition satisfying Assumption 2.2(c), a bandwidth $\ell > 0$ with
$(N / |\Omega|) \bar{\kappa}_\ell(0) > \Lambda \varepsilon$, and $x = \pi/2 \bmod 2\pi$ such that
$$\|\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u) - \bar{u}_\ell(x)\|
  > C \cdot \frac{\delta(c_{\mathrm{ctx}})}{\ell}.$$

## Main declarations

* `circlePeriod`, `cosField`: the period vector $L_0 = 2\pi$ on $\mathrm{Fin}\, 1$ and the smooth
  periodic cosine field $u(x) = \cos(x)$ on `PeriodicTorus 1 circlePeriod`.
* `cosField_isC2WithHessianBound`, `norm_cosField_le_one`: verification of Assumption 2.2(a) with
  $M = 1$ and $\|u\|_\infty \le 1$.
* `prop_quadrature_counterexample_unbounded_bandwidth`: standard-Lean-axioms counterexample to
  the literal unbounded-bandwidth form of Proposition A.4.
-/

public section

open MeasureTheory Set
open scoped Topology BoundedContinuousFunction BigOperators

namespace Papers.arxiv_2609_35531

/-- The $1$-dimensional torus period vector $L_0 = 2\pi$. -/
noncomputable abbrev circlePeriod : Fin 1 → ℝ :=
  fun _ ↦ 2 * Real.pi

/-- Definitional unfolding of `circlePeriod`. -/
theorem circlePeriod_def : circlePeriod = fun _ : Fin 1 ↦ 2 * Real.pi := by
  rfl

/-- Evaluation of `circlePeriod`. -/
@[simp]
theorem circlePeriod_apply (i : Fin 1) : circlePeriod i = 2 * Real.pi := by
  rfl

private theorem fact_circlePeriod : ∀ i : Fin 1, Fact (0 < circlePeriod i) :=
  fun _ ↦ ⟨Real.two_pi_pos⟩

private noncomputable def cosLift : AddCircle (2 * Real.pi) → ℝ :=
  Real.cos_periodic.lift

private theorem cosLift_coe (t : ℝ) : cosLift (t : AddCircle (2 * Real.pi)) = Real.cos t :=
  Real.cos_periodic.lift_coe t

private theorem continuous_cosLift : Continuous cosLift := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have heq : cosLift = AddCircle.liftIco (2 * Real.pi) 0 Real.cos := by
    ext θ
    have hθ : θ = ((AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ) : AddCircle (2 * Real.pi)) :=
      AddCircle.coe_equivIco.symm
    conv_lhs => rw [hθ]
    conv_rhs => rw [hθ]
    rw [cosLift_coe, AddCircle.liftIco_zero_coe_apply
      (by simpa using (AddCircle.equivIco (2 * Real.pi) 0 θ).2)]
  rw [heq]
  exact AddCircle.liftIco_zero_continuous (by simp) Real.continuous_cos.continuousOn

/-- The smooth periodic cosine field $u(x) = \cos(x_0)$ on `PeriodicTorus 1 circlePeriod`. -/
noncomputable def cosField :
    PeriodicTorus 1 circlePeriod →ᵇ EuclideanSpace ℝ (Fin 1) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ cosLift (x 0)))
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ ↦ continuous_cosLift.comp (PiLp.continuous_apply 2 _ 0)))
    1
    (fun x ↦ by
      have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      have hθ : ((AddCircle.equivIco (2 * Real.pi) 0 (x 0) : ℝ) : AddCircle (2 * Real.pi)) = x 0 :=
        AddCircle.coe_equivIco
      rw [PiLp.norm_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, Real.sqrt_sq_eq_abs]
      rw [← hθ, cosLift_coe]
      exact Real.abs_cos_le_one _)

/-- Coordinate evaluation of `cosField` on the covering space $\mathbb{R}^1$. -/
@[simp]
theorem cosField_torusQuot_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    cosField (torusQuot 1 circlePeriod x) i = Real.cos (x 0) := by
  have hval : cosField (torusQuot 1 circlePeriod x) i =
      cosLift ((torusQuot 1 circlePeriod x) 0) := rfl
  rw [hval, torusQuot_apply]
  exact cosLift_coe (x 0)

/-- Uniform norm bound $\|u\|_\infty \le 1$ for `cosField`. -/
theorem norm_cosField_le_one : ‖cosField‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun x ↦ ?_
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hθ : ((AddCircle.equivIco (2 * Real.pi) 0 (x 0) : ℝ) : AddCircle (2 * Real.pi)) = x 0 :=
    AddCircle.coe_equivIco
  have hval : cosField x = WithLp.toLp 2 (fun _ : Fin 1 ↦ cosLift (x 0)) := rfl
  rw [hval, PiLp.norm_eq_of_L2]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs, Real.sqrt_sq_eq_abs]
  rw [← hθ, cosLift_coe]
  exact Real.abs_cos_le_one _

/-- `cosField` satisfies Assumption 2.2(a) with Hessian bound $M = 1$. -/
theorem cosField_isC2WithHessianBound :
    IsC2WithHessianBound 1 1 circlePeriod 1 cosField := by
  rw [isC2WithHessianBound_def]
  set f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    cosField ∘ torusQuot 1 circlePeriod
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hf_eq : f = fun x ↦ Real.cos (p0 x) • e0 := by
    ext x i
    fin_cases i
    simp [f, p0, e0, EuclideanSpace.single]
  have hf_c2 : ContDiff ℝ 2 f := by
    rw [hf_eq]
    exact ((Real.contDiff_cos.of_le le_top).comp p0.contDiff).smul contDiff_const
  refine ⟨hf_c2, fun x ↦ ?_⟩
  have hf1 : ∀ y : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt f (((-Real.sin (p0 y)) • p0).smulRight e0) y := fun y ↦ by
    rw [hf_eq]
    have hcos : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (p0 z))
        ((-Real.sin (p0 y)) • p0) y :=
      (Real.hasDerivAt_cos (p0 y)).comp_hasFDerivAt y p0.hasFDerivAt
    simpa using hcos.smul_const e0
  have hfderiv : fderiv ℝ f = fun y ↦ (-Real.sin (p0 y)) • (p0.smulRight e0) := by
    funext y
    rw [(hf1 y).fderiv]
    ext v i
    simp
    ring
  have hf2 : HasFDerivAt (fderiv ℝ f)
      (((-Real.cos (p0 x)) • p0).smulRight (p0.smulRight e0)) x := by
    rw [hfderiv]
    have hsin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -Real.sin (p0 z))
        ((-Real.cos (p0 x)) • p0) x :=
      ((Real.hasDerivAt_sin (p0 x)).neg).comp_hasFDerivAt x p0.hasFDerivAt
    simpa using hsin.smul_const (p0.smulRight e0)
  refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun m ↦ ?_
  have heval : iteratedFDeriv ℝ 2 f x m =
      (-Real.cos (x 0) * (m 0 0 * m 1 0)) • e0 := by
    have hm : m = ![m 0, m 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hm, iteratedFDeriv_two_apply, hf2.fderiv]
    ext i
    fin_cases i
    simp [p0, e0, EuclideanSpace.single]
    ring
  rw [heval, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
  have he1 : ‖e0‖ = 1 := by
    simp [e0, EuclideanSpace.single]
  rw [he1, mul_one, Fin.prod_univ_two]
  have hm0 : |m 0 0| = ‖m 0‖ := by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hm1 : |m 1 0| = ‖m 1‖ := by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hm0, hm1]
  have hcos : |Real.cos (x 0)| ≤ 1 := Real.abs_cos_le_one (x 0)
  exact mul_le_mul_of_nonneg_right hcos (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem continuousSmooth_cosField_pi_div_two (ℓ : ℝ) :
    let _ : ∀ i : Fin 1, Fact (0 < circlePeriod i) := fact_circlePeriod
    continuousSmooth 1 1 circlePeriod ℓ cosField
      (torusQuot 1 circlePeriod (WithLp.toLp 2 (fun _ ↦ Real.pi / 2))) = 0 := by
  dsimp only
  have : ∀ i : Fin 1, Fact (0 < circlePeriod i) := fact_circlePeriod
  set x₀ : PeriodicTorus 1 circlePeriod :=
    torusQuot 1 circlePeriod (WithLp.toLp 2 (fun _ ↦ Real.pi / 2))
  rw [continuousSmooth_apply]
  suffices hint : ∫ y, gaussianKernel ℓ x₀ y • cosField y ∂(torusVolume 1 circlePeriod) = 0 by
    rw [hint, smul_zero]
  rw [← integral_torusVolume_add_left x₀ (fun y ↦ gaussianKernel ℓ x₀ y • cosField y)]
  have hshift :
      (∫ y, gaussianKernel ℓ x₀ (x₀ + y) • cosField (x₀ + y) ∂(torusVolume 1 circlePeriod)) =
        ∫ y, gaussianKernel ℓ 0 y • cosField (x₀ + y) ∂(torusVolume 1 circlePeriod) := by
    congr 1
    ext y
    have hdist : dist x₀ (x₀ + y) = dist 0 y := by
      rw [dist_eq_norm, dist_zero_left]
      simp
    simp [gaussianKernel_apply, hdist]
  rw [hshift, integral_torusVolume_eq_box]
  have hbox_eq :
      (∫ z in torusBox 1 circlePeriod,
          gaussianKernel ℓ 0 (torusQuot 1 circlePeriod (WithLp.toLp 2 z)) •
            cosField (x₀ + torusQuot 1 circlePeriod (WithLp.toLp 2 z))) =
        (∫ z in torusBox 1 circlePeriod,
          (Real.exp (-(z 0) ^ 2 / (2 * ℓ ^ 2)) * (-Real.sin (z 0)))) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun (measurableSet_torusBox 1 circlePeriod) fun z hz ↦ ?_
    have hz_abs : ∀ i : Fin 1, |z i| ≤ circlePeriod i / 2 := fun i ↦ by
      have hi := (mem_torusBox_iff.mp hz) i
      exact abs_le.mpr ⟨by linarith [hi.1], hi.2.le⟩
    rw [gaussianKernel_zero_torusQuot 1 circlePeriod ℓ z hz_abs]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    have hadd : x₀ + torusQuot 1 circlePeriod (WithLp.toLp 2 z) =
        torusQuot 1 circlePeriod (WithLp.toLp 2 (fun _ ↦ Real.pi / 2 + z 0)) := by
      ext i
      fin_cases i
      simp [x₀, torusQuot_apply, QuotientAddGroup.mk_add]
    rw [hadd]
    ext i
    fin_cases i
    simp only [PiLp.smul_apply, smul_eq_mul, cosField_torusQuot_apply]
    have hsing : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp ⟨0, by omega⟩ = 1 := by
      simp [EuclideanSpace.single]
    rw [hsing, mul_one, add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
  rw [hbox_eq]
  suffices hzero :
      ∫ z in torusBox 1 circlePeriod,
        Real.exp (-(z 0) ^ 2 / (2 * ℓ ^ 2)) * (-Real.sin (z 0)) = 0 by
    rw [hzero, zero_smul]
  have hfac : ∀ z : Fin 1 → ℝ,
      Real.exp (-(z 0) ^ 2 / (2 * ℓ ^ 2)) * (-Real.sin (z 0)) =
        ∏ i : Fin 1, (Real.exp (-(z i) ^ 2 / (2 * ℓ ^ 2)) * (-Real.sin (z i))) := fun z ↦ by
    simp
  simp_rw [hfac]
  rw [torusBox_def,
    show (volume : Measure (Fin 1 → ℝ)) =
      Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ)) from rfl,
    Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun _ t ↦ Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) * (-Real.sin t))]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, circlePeriod_apply]
  have hhalf : 2 * Real.pi / 2 = Real.pi := by ring
  have hneg_half : -(2 * Real.pi) / 2 = -Real.pi := by ring
  rw [hhalf, hneg_half, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hodd := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) * (-Real.sin t))
  simp only [neg_neg, neg_sq, Real.sin_neg] at hodd
  have hodd' : ∫ t in (-Real.pi)..Real.pi, Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) * Real.sin t =
      -(∫ t in (-Real.pi)..Real.pi, Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) * (-Real.sin t)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  linarith

private noncomputable def ceNodeAngle (k : ℕ) (j : Fin (2 * k)) : ℝ :=
  if j.val < k then (j.val : ℝ) * (Real.pi / (k : ℝ))
  else ((j.val : ℝ) + 1 / 2) * (Real.pi / (k : ℝ))

private noncomputable def ceNodes (k : ℕ) (j : Fin (2 * k)) : PeriodicTorus 1 circlePeriod :=
  torusQuot 1 circlePeriod (WithLp.toLp 2 (fun _ ↦ ceNodeAngle k j))

private noncomputable def ceCells (k : ℕ) (j : Fin (2 * k)) :
    Set (PeriodicTorus 1 circlePeriod) :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  {y | (AddCircle.equivIco (2 * Real.pi) 0 (y 0) : ℝ) ∈
    Set.Ico ((j.val : ℝ) * (Real.pi / (k : ℝ))) (((j.val : ℝ) + 1) * (Real.pi / (k : ℝ)))}

private theorem sum_cos_ceNodeAngle {k : ℕ} (hk : 0 < k) :
    ∑ j : Fin (2 * k), Real.cos (ceNodeAngle k j) = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hsplit : ∑ j : Fin (2 * k), Real.cos (ceNodeAngle k j) =
      (∑ m : Fin k, Real.cos ((m.val : ℝ) * (Real.pi / (k : ℝ)))) +
        (∑ m : Fin k, Real.cos (((k + m.val : ℕ) : ℝ) * (Real.pi / (k : ℝ)) +
          (1 / 2 : ℝ) * (Real.pi / (k : ℝ)))) := by
    let e : Fin (k + k) ≃ Fin (2 * k) := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [ceNodeAngle, e]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hge : ¬ ((e (Fin.natAdd k m)).val < k) := by simp [e]
      simp only [ceNodeAngle, hge, ite_false]
      congr 1
      have hval : ((e (Fin.natAdd k m)).val : ℝ) = ((k + m.val : ℕ) : ℝ) := by
        simp [e, add_comm]
      rw [hval]
      ring
  have hfirst : ∑ m : Fin k, Real.cos ((m.val : ℝ) * (Real.pi / (k : ℝ))) = 1 := by
    have h0 : (⟨0, hk⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have hcos0 : Real.cos (((⟨0, hk⟩ : Fin k).val : ℝ) * (Real.pi / (k : ℝ))) = 1 := by simp
    rw [hcos0]
    suffices hrest : ∑ m ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k),
        Real.cos ((m.val : ℝ) * (Real.pi / (k : ℝ))) = 0 by
      linarith
    set S : Finset (Fin k) := Finset.univ.erase ⟨0, hk⟩
    have hbij : ∑ m ∈ S, Real.cos ((m.val : ℝ) * (Real.pi / (k : ℝ))) =
        ∑ m ∈ S, -Real.cos ((m.val : ℝ) * (Real.pi / (k : ℝ))) := by
      refine Finset.sum_bij (fun m hm ↦ ⟨k - m.val, by
          have hm0 : m.val ≠ 0 := by
            intro h
            exact (Finset.mem_erase.mp hm).1 (Fin.ext h)
          omega⟩) ?_ ?_ ?_ ?_
      · intro m hm
        have hm0 : m.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        ext
        omega
      · intro m hm
        have hm0 : m.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
        refine ⟨⟨k - m.val, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        · ext
          dsimp only
          omega
      · intro m hm
        have hcast : ((k - m.val : ℕ) : ℝ) = (k : ℝ) - (m.val : ℝ) :=
          Nat.cast_sub m.isLt.le
        rw [hcast]
        have harg : ((k : ℝ) - (m.val : ℝ)) * (Real.pi / (k : ℝ)) =
            Real.pi - (m.val : ℝ) * (Real.pi / (k : ℝ)) := by
          field_simp [hk_ne]
        rw [harg, Real.cos_pi_sub, neg_neg]
    rw [Finset.sum_neg_distrib] at hbij
    linarith
  have hsecond : ∑ m : Fin k, Real.cos (((k + m.val : ℕ) : ℝ) * (Real.pi / (k : ℝ)) +
      (1 / 2 : ℝ) * (Real.pi / (k : ℝ))) = 0 := by
    have hbij : ∑ m : Fin k, Real.cos (((k + m.val : ℕ) : ℝ) * (Real.pi / (k : ℝ)) +
          (1 / 2 : ℝ) * (Real.pi / (k : ℝ))) =
        ∑ m : Fin k, -Real.cos (((k + m.val : ℕ) : ℝ) * (Real.pi / (k : ℝ)) +
          (1 / 2 : ℝ) * (Real.pi / (k : ℝ))) := by
      refine Finset.sum_bij (fun m _ ↦ ⟨k - 1 - m.val, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun m₁ _ m₂ _ heq ↦ by
          have hval := congrArg Fin.val heq
          dsimp only at hval
          ext
          omega)
        (fun m _ ↦ ⟨⟨k - 1 - m.val, by omega⟩, Finset.mem_univ _, by ext; dsimp only; omega⟩)
        (fun m _ ↦ ?_)
      have hcast : ((k + (k - 1 - m.val) : ℕ) : ℝ) = 2 * (k : ℝ) - 1 - (m.val : ℝ) := by
        have hle : m.val + 1 ≤ k := m.isLt
        have : (k + (k - 1 - m.val) : ℕ) + (m.val + 1) = 2 * k := by omega
        have h' : ((k + (k - 1 - m.val) : ℕ) : ℝ) + ((m.val : ℝ) + 1) = 2 * (k : ℝ) := by
          exact_mod_cast this
        linarith
      rw [hcast]
      have harg : (2 * (k : ℝ) - 1 - (m.val : ℝ)) * (Real.pi / (k : ℝ)) +
            (1 / 2 : ℝ) * (Real.pi / (k : ℝ)) =
          (Real.pi -
            (((k + m.val : ℕ) : ℝ) * (Real.pi / (k : ℝ)) +
              (1 / 2 : ℝ) * (Real.pi / (k : ℝ)))) + 2 * Real.pi := by
        push_cast
        field_simp [hk_ne]
        ring
      rw [harg, Real.cos_periodic, Real.cos_pi_sub, neg_neg]
    rw [Finset.sum_neg_distrib] at hbij
    linarith
  rw [hsplit, hfirst, hsecond, add_zero]

private theorem ceCells_hasEqualVolumePartition {k : ℕ} (hk : 0 < k) :
    let _ : ∀ i : Fin 1, Fact (0 < circlePeriod i) := fact_circlePeriod
    HasEqualVolumePartition 1 (2 * k) circlePeriod (ceNodes k) (ceCells k) := by
  dsimp only
  have : ∀ i : Fin 1, Fact (0 < circlePeriod i) := fact_circlePeriod
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  set h : ℝ := Real.pi / (k : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos (Nat.cast_pos.mpr hk)
  have h2kh : (2 * k : ℝ) * h = 2 * Real.pi := by
    dsimp only [h]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk_ne]
  rw [hasEqualVolumePartition_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hmeas_map : Measurable (fun y : PeriodicTorus 1 circlePeriod ↦
        (AddCircle.equivIco (2 * Real.pi) 0 (y 0) : ℝ)) :=
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable).comp
        (PiLp.continuous_apply 2 (fun i : Fin 1 ↦ AddCircle (circlePeriod i)) 0).measurable
    exact measurableSet_Ico.preimage hmeas_map
  · intro i j hij
    refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
    simp only [ceCells, Set.mem_ofPred_eq] at hyi hyj
    have hne : i.val ≠ j.val := fun hval ↦ hij (Fin.ext hval)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      have : ((i.val : ℝ) + 1) * h ≤ (j.val : ℝ) * h := mul_le_mul_of_nonneg_right hle hh_pos.le
      linarith [hyi.2, hyj.1]
    · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
      have : ((j.val : ℝ) + 1) * h ≤ (i.val : ℝ) * h := mul_le_mul_of_nonneg_right hle hh_pos.le
      linarith [hyj.2, hyi.1]
  · ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    set t : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (y 0) : ℝ)
    have ht : t ∈ Set.Ico 0 (0 + 2 * Real.pi) := (AddCircle.equivIco (2 * Real.pi) 0 (y 0)).2
    have ht0 : 0 ≤ t := ht.1
    have ht2pi : t < 2 * Real.pi := by linarith [ht.2]
    set j_nat : ℕ := Nat.floor (t / h)
    have hj_lt : j_nat < 2 * k := by
      have hdiv_lt : t / h < (2 * k : ℕ) := by
        rw [div_lt_iff₀ hh_pos]
        push_cast
        linarith [h2kh]
      exact (Nat.floor_lt (div_nonneg ht0 hh_pos.le)).mpr hdiv_lt
    refine ⟨⟨j_nat, hj_lt⟩, ?_⟩
    simp only [ceCells, Set.mem_ofPred_eq]
    constructor
    · exact (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg ht0 hh_pos.le))
    · exact (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (t / h))
  · intro j
    simp only [ceCells, Set.mem_ofPred_eq]
    have hmem_2pi : ceNodeAngle k j ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by
      rw [zero_add]
      dsimp only [ceNodeAngle]
      split_ifs with hlt
      · constructor
        · positivity
        · have hj : (j.val : ℝ) < (2 * k : ℝ) := by exact_mod_cast j.isLt
          calc
            (j.val : ℝ) * h < (2 * k : ℝ) * h := mul_lt_mul_of_pos_right hj hh_pos
            _ = 2 * Real.pi := h2kh
      · constructor
        · positivity
        · have hj : (j.val : ℝ) + 1 / 2 < (2 * k : ℝ) := by
            have : (j.val : ℝ) + 1 ≤ (2 * k : ℝ) := by exact_mod_cast j.isLt
            linarith
          calc
            ((j.val : ℝ) + 1 / 2) * h < (2 * k : ℝ) * h := mul_lt_mul_of_pos_right hj hh_pos
            _ = 2 * Real.pi := h2kh
    have hequiv : (AddCircle.equivIco (2 * Real.pi) 0 ((ceNodes k j) 0) : ℝ) = ceNodeAngle k j := by
      dsimp only [ceNodes]
      simp [torusQuot_apply, AddCircle.equivIco_coe_of_mem hmem_2pi]
    rw [hequiv]
    dsimp only [ceNodeAngle]
    split_ifs with hlt
    · exact ⟨le_rfl, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  · intro j
    have hdiam_le : Metric.diam (ceCells k j) ≤ h := by
      refine Metric.diam_le_of_forall_dist_le hh_pos.le fun y₁ hy₁ y₂ hy₂ ↦ ?_
      simp only [ceCells, Set.mem_ofPred_eq] at hy₁ hy₂
      set t₁ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (y₁ 0) : ℝ)
      set t₂ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (y₂ 0) : ℝ)
      have habs : |t₁ - t₂| ≤ h := by
        rw [abs_le]
        constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
      have hdist_eq : dist y₁ y₂ = ‖y₁ 0 - y₂ 0‖ := by
        rw [dist_eq_norm, PiLp.norm_eq_of_L2]
        simp [Real.sqrt_sq (norm_nonneg _)]
      rw [hdist_eq]
      have hsub : y₁ 0 - y₂ 0 = ((t₁ - t₂ : ℝ) : AddCircle (2 * Real.pi)) := by
        have h1 : ((t₁ : ℝ) : AddCircle (2 * Real.pi)) = y₁ 0 := AddCircle.coe_equivIco
        have h2 : ((t₂ : ℝ) : AddCircle (2 * Real.pi)) = y₂ 0 := AddCircle.coe_equivIco
        rw [← h1, ← h2, QuotientAddGroup.mk_sub]
      rw [hsub]
      have hle_pi : |t₁ - t₂| ≤ (2 * Real.pi) / 2 := by
        have : h ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hk)
        linarith
      have hnorm : ‖((t₁ - t₂ : ℝ) : AddCircle (2 * Real.pi))‖ = |t₁ - t₂| := by
        rw [AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne',
          abs_of_pos Real.two_pi_pos]
        exact hle_pi
      rw [hnorm]
      exact habs
    have hfill_ge : h / 2 ≤ Metric.fillDistance (Set.range (ceNodes k)) Set.univ := by
      set p : PeriodicTorus 1 circlePeriod :=
        torusQuot 1 circlePeriod (WithLp.toLp 2 (fun _ ↦ h / 2))
      have hinf_le : Metric.infDist p (Set.range (ceNodes k)) ≤
          Metric.fillDistance (Set.range (ceNodes k)) Set.univ :=
        Metric.le_fillDistance_of_mem (isCompact_periodicTorus 1 circlePeriod).isBounded
          (Set.mem_univ p)
      refine le_trans ?_ hinf_le
      have hne : (Set.range (ceNodes k)).Nonempty := ⟨ceNodes k ⟨0, by omega⟩, ⟨_, rfl⟩⟩
      rw [Metric.le_infDist hne]
      rintro _ ⟨i, rfl⟩
      have hdist_eq : dist p (ceNodes k i) =
          ‖((ceNodeAngle k i - h / 2 : ℝ) : AddCircle (2 * Real.pi))‖ := by
        rw [dist_eq_norm, PiLp.norm_eq_of_L2]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Real.sqrt_sq (norm_nonneg _)]
        have hsub : (p - ceNodes k i) 0 =
            -((ceNodeAngle k i - h / 2 : ℝ) : AddCircle (2 * Real.pi)) := by
          dsimp only [p, ceNodes]
          simp only [PiLp.sub_apply, torusQuot_apply]
          rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_neg]
          congr 1
          ring
        rw [hsub, norm_neg]
      rw [hdist_eq]
      by_cases hi0 : i.val = 0
      · have hang : ceNodeAngle k i = 0 := by simp [ceNodeAngle, hi0, hk]
        rw [hang, zero_sub]
        have hle_pi : |-(h / 2)| ≤ 2 * Real.pi / 2 := by
          have : h ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hk)
          rw [abs_neg, abs_of_pos (by positivity)]
          linarith
        have hnorm : ‖((-(h / 2) : ℝ) : AddCircle (2 * Real.pi))‖ = |-(h / 2)| := by
          rw [AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne',
            abs_of_pos Real.two_pi_pos]
          exact hle_pi
        rw [hnorm, abs_neg, abs_of_pos (by positivity)]
      · have hge_h : h ≤ ceNodeAngle k i := by
          dsimp only [ceNodeAngle]
          split_ifs with hlt
          · have h1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
            nlinarith
          · have h1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
            nlinarith
        have hle_top : ceNodeAngle k i ≤ 2 * Real.pi - h / 2 := by
          dsimp only [ceNodeAngle]
          split_ifs with hlt
          · have hle : (i.val : ℝ) + 1 ≤ (2 * k : ℝ) := by exact_mod_cast i.isLt
            nlinarith [h2kh]
          · have hle : (i.val : ℝ) + 1 ≤ (2 * k : ℝ) := by exact_mod_cast i.isLt
            nlinarith [h2kh]
        set d : ℝ := ceNodeAngle k i - h / 2
        have hd_lo : h / 2 ≤ d := by dsimp only [d]; linarith
        have hd_hi : d ≤ 2 * Real.pi - h := by dsimp only [d]; linarith
        by_cases hd_pi : d ≤ Real.pi
        · have hnorm : ‖((d : ℝ) : AddCircle (2 * Real.pi))‖ = |d| := by
            rw [AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne',
              abs_of_pos Real.two_pi_pos, abs_of_nonneg (by linarith)]
            linarith
          rw [hnorm, abs_of_nonneg (by linarith)]
          exact hd_lo
        · push Not at hd_pi
          have hshift : ((d : ℝ) : AddCircle (2 * Real.pi)) =
              ((d - 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
            have : d = (d - 2 * Real.pi) + 2 * Real.pi := by ring
            conv_lhs => rw [this, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
          rw [hshift]
          have hnorm : ‖((d - 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ =
              |d - 2 * Real.pi| := by
            rw [AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne',
              abs_of_pos Real.two_pi_pos, abs_of_neg (by linarith)]
            linarith
          rw [hnorm, abs_of_neg (by linarith)]
          linarith
    linarith
  · intro j
    rw [Measure.real_def, torusVolume_def, torusTotalVolume_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, circlePeriod_apply]
    have hmeas_cell : MeasurableSet (ceCells k j) := by
      have hmeas_map : Measurable (fun y : PeriodicTorus 1 circlePeriod ↦
          (AddCircle.equivIco (2 * Real.pi) 0 (y 0) : ℝ)) :=
        (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable).comp
          (PiLp.continuous_apply 2 (fun i : Fin 1 ↦ AddCircle (circlePeriod i)) 0).measurable
      exact measurableSet_Ico.preimage hmeas_map
    rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hmeas_cell]
    set I : Set ℝ := Set.Ico ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h)
    set A : Set (AddCircle (2 * Real.pi)) :=
      (fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) ⁻¹' I
    have hpre : WithLp.toLp 2 ⁻¹' ceCells k j = Set.univ.pi (fun _ : Fin 1 ↦ A) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_one]
      rfl
    rw [hpre, Measure.pi_pi]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    have hmeas_I : MeasurableSet I := measurableSet_Ico
    have hmap := AddCircle.map_coe_equivIco_volume (T := 2 * Real.pi) 0
    have hmeas_eq : Measurable (fun θ : AddCircle (2 * Real.pi) ↦
        (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
    have hA : (volume : Measure (AddCircle (2 * Real.pi))) A =
        ((volume : Measure ℝ).restrict (Set.Ico 0 (0 + 2 * Real.pi))) I := by
      rw [← hmap, Measure.map_apply hmeas_eq hmeas_I]
    rw [hA, Measure.restrict_apply hmeas_I]
    have hsub : I ⊆ Set.Ico 0 (0 + 2 * Real.pi) := by
      intro t ht
      rw [zero_add]
      have hle : (j.val : ℝ) + 1 ≤ (2 * k : ℝ) := by exact_mod_cast j.isLt
      exact ⟨le_trans (by positivity) ht.1, lt_of_lt_of_le ht.2 (by nlinarith [h2kh])⟩
    rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    dsimp only [h]
    push_cast
    field_simp [hk_ne]
    ring

/-- **Counterexample to the literal unbounded-bandwidth form of Proposition A.4 (`prop:quadrature`,
`main.tex:613-619`)**: without an upper bound $\ell \le \ell_0$ on the bandwidth, no constant $C$
independent of $\ell$ can bound
$\|\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u) - \bar{u}_\ell(x)\|$
by $C \cdot \delta(c_{\mathrm{ctx}}) / \ell$, even when Assumption 2.2 holds with $M = 1$,
$\|u\|_\infty \le 1$, and $(N / |\Omega|) \bar{\kappa}_\ell(0) > \Lambda \varepsilon$ for any
prescribed threshold $\Lambda$. -/
theorem prop_quadrature_counterexample_unbounded_bandwidth
    (C : ℝ) (ε : ℝ) (hε : 0 ≤ ε) (Λ : ℝ) :
    let _ : ∀ i : Fin 1, Fact (0 < circlePeriod i) := fun _ ↦ ⟨Real.two_pi_pos⟩
    ∃ (N : ℕ) (_ : 0 < N)
      (u : PeriodicTorus 1 circlePeriod →ᵇ EuclideanSpace ℝ (Fin 1))
      (c : Fin N → PeriodicTorus 1 circlePeriod)
      (V : Fin N → Set (PeriodicTorus 1 circlePeriod))
      (ℓ : ℝ) (x : PeriodicTorus 1 circlePeriod),
      IsC2WithHessianBound 1 1 circlePeriod 1 u ∧
      ‖u‖ ≤ 1 ∧
      HasEqualVolumePartition 1 N circlePeriod c V ∧
      0 < ℓ ∧
      Λ * ε < (N : ℝ) / torusTotalVolume 1 circlePeriod *
        kernelIntegral 1 circlePeriod ℓ 0 ∧
      C * (Metric.fillDistance (Set.range c) Set.univ / ℓ) <
        ‖normalizedSignalChannel ℓ ε c u x -
          continuousSmooth 1 1 circlePeriod ℓ u x‖ := by
  have : ∀ i : Fin 1, Fact (0 < circlePeriod i) := fact_circlePeriod
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max 0 (Λ * ε))
  set k : ℕ := max 1 k₀
  have hk_pos : 0 < k := lt_of_lt_of_le (by norm_num) (le_max_left 1 k₀)
  have hk_gt : Λ * ε < (k : ℝ) := lt_of_le_of_lt (le_max_right 0 (Λ * ε))
    (lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_right 1 k₀))
  set x₀ : PeriodicTorus 1 circlePeriod :=
    torusQuot 1 circlePeriod (WithLp.toLp 2 (fun _ ↦ Real.pi / 2))
  set B : ℝ := max (Real.pi * Real.sqrt (2 * (k : ℝ)))
    (max Real.pi (2 * (max C 0 * Real.pi + 1) * (2 * (k : ℝ) + ε)))
  set ℓ : ℝ := B + 1
  have hB_nn : 0 ≤ B := le_trans Real.pi_pos.le (le_trans (le_max_left _ _) (le_max_right _ _))
  have hℓ_pos : 0 < ℓ := by linarith
  have hℓ_ge_pi : Real.pi ≤ ℓ := by
    have : Real.pi ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hℓ_sq_ge : 2 * (k : ℝ) * Real.pi ^ 2 ≤ ℓ ^ 2 := by
    have h1 : Real.pi * Real.sqrt (2 * (k : ℝ)) ≤ ℓ := by
      have : Real.pi * Real.sqrt (2 * (k : ℝ)) ≤ B := le_max_left _ _
      linarith
    have h2 : (Real.pi * Real.sqrt (2 * (k : ℝ))) ^ 2 ≤ ℓ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    linarith
  refine ⟨2 * k, by omega, cosField, ceNodes k, ceCells k, ℓ, x₀,
    cosField_isC2WithHessianBound, norm_cosField_le_one,
    ceCells_hasEqualVolumePartition hk_pos, hℓ_pos, ?_, ?_⟩
  · -- Show Λ * ε < (2 * k / |Ω|) * bar_κ
    have hκ_ge : Real.pi ≤ kernelIntegral 1 circlePeriod ℓ 0 := by
      rw [kernelIntegral_zero_eq_prod]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, circlePeriod_apply]
      have hhalf : 2 * Real.pi / 2 = Real.pi := by ring
      have hneg : -(2 * Real.pi) / 2 = -Real.pi := by ring
      rw [hhalf, hneg]
      have hlow : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
          (1 / 2 : ℝ) ≤ Real.exp (-t ^ 2 / (2 * ℓ ^ 2)) := fun t ht ↦ by
        have ht_sq : t ^ 2 ≤ Real.pi ^ 2 := by
          have habs : |t| ≤ Real.pi := abs_le.mpr ht
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) habs 2
        have hdiv : -t ^ 2 / (2 * ℓ ^ 2) ≥ -(1 / 2 : ℝ) := by
          have hpi_le : Real.pi ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hℓ_ge_pi 2
          have hnum : t ^ 2 ≤ ℓ ^ 2 := ht_sq.trans hpi_le
          have hpos : (0 : ℝ) < 2 * ℓ ^ 2 := by positivity
          rw [ge_iff_le, neg_div, neg_le_neg_iff, div_le_iff₀ hpos]
          linarith
        have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ))
          linarith
        exact hexp.trans (Real.exp_le_exp.mpr hdiv)
      have hint_mono := intervalIntegral.integral_mono_on
        (μ := volume) (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_pos])
        (intervalIntegrable_const (μ := volume))
        ((show Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * ℓ ^ 2))) by fun_prop)
          |>.intervalIntegrable _ _)
        hlow
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_mono
      linarith
    rw [torusTotalVolume_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, circlePeriod_apply]
    have hge_k : (k : ℝ) ≤
        ((2 * k : ℕ) : ℝ) / (2 * Real.pi) * kernelIntegral 1 circlePeriod ℓ 0 := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      calc
        (k : ℝ) = ((2 * k : ℕ) : ℝ) / (2 * Real.pi) * Real.pi := by
          push_cast
          field_simp [h2pi_pos.ne']
        _ ≤ ((2 * k : ℕ) : ℝ) / (2 * Real.pi) * kernelIntegral 1 circlePeriod ℓ 0 :=
          mul_le_mul_of_nonneg_left hκ_ge (by positivity)
    exact lt_of_lt_of_le hk_gt hge_k
  · -- Show C * (δ / ℓ) < ‖û - ū_ℓ‖
    have hu_bar : continuousSmooth 1 1 circlePeriod ℓ cosField x₀ = 0 :=
      continuousSmooth_cosField_pi_div_two ℓ
    rw [hu_bar, sub_zero]
    have hdist_le : ∀ j : Fin (2 * k), dist x₀ (ceNodes k j) ≤ Real.pi := fun j ↦ by
      rw [dist_eq_norm, PiLp.norm_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Real.sqrt_sq (norm_nonneg _)]
      have h := AddCircle.norm_le_half_period (p := 2 * Real.pi)
        (x := (x₀ - ceNodes k j) 0) Real.two_pi_pos.ne'
      rw [abs_of_pos Real.two_pi_pos] at h
      linarith
    have hkern_close : ∀ j : Fin (2 * k),
        1 - Real.pi ^ 2 / (2 * ℓ ^ 2) ≤ gaussianKernel ℓ x₀ (ceNodes k j) := fun j ↦ by
      rw [gaussianKernel_apply]
      have hsq : dist x₀ (ceNodes k j) ^ 2 ≤ Real.pi ^ 2 :=
        pow_le_pow_left₀ dist_nonneg (hdist_le j) 2
      have harg : -Real.pi ^ 2 / (2 * ℓ ^ 2) ≤ -(dist x₀ (ceNodes k j)) ^ 2 / (2 * ℓ ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      have h1 := Real.add_one_le_exp (-Real.pi ^ 2 / (2 * ℓ ^ 2))
      have h2 := Real.exp_le_exp.mpr harg
      rw [neg_div] at h1 h2
      linarith
    have hraw_ge : (1 / 2 : ℝ) ≤ (rawSignalChannel ℓ (ceNodes k) cosField x₀) 0 := by
      have hsum_eq : (rawSignalChannel ℓ (ceNodes k) cosField x₀) 0 =
          ∑ j : Fin (2 * k), gaussianKernel ℓ x₀ (ceNodes k j) * Real.cos (ceNodeAngle k j) := by
        rw [rawSignalChannel_apply]
        change (WithLp.ofLp (∑ j : Fin (2 * k),
            gaussianKernel ℓ x₀ (ceNodes k j) • cosField (ceNodes k j))) 0 = _
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [ceNodes, PiLp.smul_apply, smul_eq_mul]
      rw [hsum_eq]
      have hdiff_le :
          |∑ j : Fin (2 * k),
              (gaussianKernel ℓ x₀ (ceNodes k j) - 1) * Real.cos (ceNodeAngle k j)| ≤ 1 / 2 := by
        calc
          |∑ j : Fin (2 * k),
              (gaussianKernel ℓ x₀ (ceNodes k j) - 1) * Real.cos (ceNodeAngle k j)|
              ≤ ∑ j : Fin (2 * k),
                  |(gaussianKernel ℓ x₀ (ceNodes k j) - 1) * Real.cos (ceNodeAngle k j)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (2 * k), (Real.pi ^ 2 / (2 * ℓ ^ 2)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hk_abs : |gaussianKernel ℓ x₀ (ceNodes k j) - 1| ≤ Real.pi ^ 2 / (2 * ℓ ^ 2) := by
              rw [abs_of_nonpos (sub_nonpos.mpr (gaussianKernel_le_one ℓ x₀ (ceNodes k j)))]
              linarith [hkern_close j]
            calc
              |gaussianKernel ℓ x₀ (ceNodes k j) - 1| * |Real.cos (ceNodeAngle k j)|
                  ≤ (Real.pi ^ 2 / (2 * ℓ ^ 2)) * 1 :=
                mul_le_mul hk_abs (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              _ = Real.pi ^ 2 / (2 * ℓ ^ 2) := mul_one _
          _ = (2 * (k : ℝ)) * (Real.pi ^ 2 / (2 * ℓ ^ 2)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
          _ ≤ 1 / 2 := by
            have hpos : (0 : ℝ) < 2 * ℓ ^ 2 := by positivity
            have : (2 * (k : ℝ)) * (Real.pi ^ 2 / (2 * ℓ ^ 2)) =
                (2 * (k : ℝ) * Real.pi ^ 2) / (2 * ℓ ^ 2) := by ring
            rw [this, div_le_iff₀ hpos]
            linarith [hℓ_sq_ge]
      have hre : (∑ j : Fin (2 * k),
            gaussianKernel ℓ x₀ (ceNodes k j) * Real.cos (ceNodeAngle k j)) - 1 =
          ∑ j : Fin (2 * k),
            (gaussianKernel ℓ x₀ (ceNodes k j) - 1) * Real.cos (ceNodeAngle k j) := by
        conv_lhs => rw [← sum_cos_ceNodeAngle hk_pos]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [(abs_le.mp hdiff_le).1, hre]
    have hρ_le : densityChannel ℓ (ceNodes k) x₀ ≤ 2 * (k : ℝ) := by
      rw [densityChannel_apply]
      calc
        ∑ j : Fin (2 * k), gaussianKernel ℓ x₀ (ceNodes k j)
            ≤ ∑ _j : Fin (2 * k), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ gaussianKernel_le_one ℓ x₀ (ceNodes k j)
        _ = 2 * (k : ℝ) := by simp [Nat.cast_mul]
    have hρ_pos : 0 < densityChannel ℓ (ceNodes k) x₀ + ε :=
      add_pos_of_pos_of_nonneg (densityChannel_pos (by omega) ℓ (ceNodes k) x₀) hε
    have hnorm_ge : (1 / 2 : ℝ) / (2 * (k : ℝ) + ε) ≤
        ‖normalizedSignalChannel ℓ ε (ceNodes k) cosField x₀‖ := by
      have hcoord : (1 / 2 : ℝ) / (2 * (k : ℝ) + ε) ≤
          (normalizedSignalChannel ℓ ε (ceNodes k) cosField x₀) 0 := by
        rw [normalizedSignalChannel_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
        calc
          (1 / 2 : ℝ) / (2 * (k : ℝ) + ε)
              ≤ (1 / 2 : ℝ) / (densityChannel ℓ (ceNodes k) x₀ + ε) :=
            div_le_div_of_nonneg_left (by norm_num) hρ_pos (by linarith)
          _ ≤ (rawSignalChannel ℓ (ceNodes k) cosField x₀) 0 /
                (densityChannel ℓ (ceNodes k) x₀ + ε) :=
            div_le_div_of_nonneg_right hraw_ge hρ_pos.le
      have hnorm_eq : ‖normalizedSignalChannel ℓ ε (ceNodes k) cosField x₀‖ =
          |(normalizedSignalChannel ℓ ε (ceNodes k) cosField x₀) 0| := by
        rw [PiLp.norm_eq_of_L2]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rw [hnorm_eq]
      exact hcoord.trans (le_abs_self _)
    have hfill_le : Metric.fillDistance (Set.range (ceNodes k)) Set.univ ≤ Real.pi := by
      rw [Metric.fillDistance_le_iff Set.univ_nonempty
        (isCompact_periodicTorus 1 circlePeriod).isBounded]
      intro y _
      refine (Metric.infDist_le_dist_of_mem
        (Set.mem_range_self (⟨0, by omega⟩ : Fin (2 * k)))).trans ?_
      rw [dist_eq_norm, PiLp.norm_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Real.sqrt_sq (norm_nonneg _)]
      have h := AddCircle.norm_le_half_period (p := 2 * Real.pi)
        (x := (y - ceNodes k ⟨0, by omega⟩) 0) Real.two_pi_pos.ne'
      rw [abs_of_pos Real.two_pi_pos] at h
      linarith
    have hfill_nn : 0 ≤ Metric.fillDistance (Set.range (ceNodes k)) Set.univ :=
      Metric.fillDistance_nonneg _ _
    have hden_pos : 0 < 2 * (k : ℝ) + ε := by positivity
    have hℓ_big : 2 * (max C 0 * Real.pi + 1) * (2 * (k : ℝ) + ε) < ℓ := by
      have : 2 * (max C 0 * Real.pi + 1) * (2 * (k : ℝ) + ε) ≤ B :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hC_lt : C * (Metric.fillDistance (Set.range (ceNodes k)) Set.univ / ℓ) <
        (1 / 2 : ℝ) / (2 * (k : ℝ) + ε) := by
      calc
        C * (Metric.fillDistance (Set.range (ceNodes k)) Set.univ / ℓ)
            ≤ max C 0 * (Metric.fillDistance (Set.range (ceNodes k)) Set.univ / ℓ) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (div_nonneg hfill_nn hℓ_pos.le)
        _ ≤ max C 0 * (Real.pi / ℓ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfill_le hℓ_pos.le)
            (le_max_right C 0)
        _ < (max C 0 * Real.pi + 1) / ℓ := by
          rw [← mul_div_assoc]
          exact div_lt_div_of_pos_right (by linarith) hℓ_pos
        _ < (1 / 2 : ℝ) / (2 * (k : ℝ) + ε) := by
          rw [div_lt_div_iff₀ hℓ_pos hden_pos]
          linarith
    exact lt_of_lt_of_le hC_lt hnorm_ge

end Papers.arxiv_2609_35531
