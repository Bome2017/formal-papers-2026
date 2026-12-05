module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava,
"An Oskolkov--Zhizhiashvili Criterion for Rectangular Fourier Sums",
arXiv:2606.12920 (v1), https://arxiv.org/abs/2606.12920v1.
Original paper copyright (c) 2026 Ushangi Goginava, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2606_12920/README.md.
-/

public import PaperLib.Analysis.Fourier.Summability.Convergence

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Multidimensional Periodic Torus, Rectangular Fourier Sums, and $L^p$ Moduli of Continuity

This module formalizes the foundational notation, harmonic-analysis operators, $L^p$ moduli of
continuity, iterated-logarithm scales, and Pringsheim convergence filter on the $d$-dimensional
$2\pi$-periodic torus $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$ from Sections 1 and 2 of
Ushangi Goginava, *"An Oskolkov--Zhizhiashvili Criterion for Rectangular Fourier Sums"*
(`arXiv:2606.12920v1`).

## Main declarations

* `Papers.arxiv_2606_12920.instFactTwoPiPosPeriodicTorus`, `Papers.arxiv_2606_12920.PeriodicTorus`,
  `Papers.arxiv_2606_12920.periodicTorusHaar`,
  `Papers.arxiv_2606_12920.exists_real_lift_norm_addCircle_two_pi`,
  `Papers.arxiv_2606_12920.norm_addCircle_two_pi_le_pi`,
  `Papers.arxiv_2606_12920.norm_coord_le_norm_periodicTorus`,
  `Papers.arxiv_2606_12920.norm_periodicTorus_eq_sup`: the $d$-dimensional torus carrier, normalized
  Haar probability measure, translation/negation invariance instances, and coordinate sup-norm
  bounds.
* `Papers.arxiv_2606_12920.multiFourier`,
  `Papers.arxiv_2606_12920.integral_multiFourier_mul_multiFourier_neg`,
  `Papers.arxiv_2606_12920.multiFourierCoeff`,
  `Papers.arxiv_2606_12920.sum_norm_sq_multiFourierCoeff_le`: multidimensional Fourier characters
  $e_{\mathbf{k}}(x) = e^{i \mathbf{k} \cdot x}$, character orthogonality, Fourier coefficients,
  and finite Bessel's inequality.
* `Papers.arxiv_2606_12920.rectFreqBox`, `Papers.arxiv_2606_12920.rectPartialSum`,
  `Papers.arxiv_2606_12920.multiCircleConv`, `Papers.arxiv_2606_12920.eLpNorm_multiCircleConv_le`,
  `Papers.arxiv_2606_12920.multiFourierCoeff_multiCircleConv`,
  `Papers.arxiv_2606_12920.rectDirichletKernel`,
  `Papers.arxiv_2606_12920.rectPartialSum_eq_multiCircleConv`: symmetric rectangular frequency
  boxes, rectangular Fourier partial sums $S_{\mathbf{n}} f$, torus convolution, Young's $L^1$-$L^p$
  inequality, the convolution theorem, and the product Dirichlet kernel representation.
* `Papers.arxiv_2606_12920.IsMultiTrigPoly`, `Papers.arxiv_2606_12920.HasRectSpectrumLe`,
  `Papers.arxiv_2606_12920.eq_sum_rectFreqBox_of_isMultiTrigPoly_of_hasRectSpectrumLe`,
  `Papers.arxiv_2606_12920.rectPartialSum_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe`:
  multidimensional trigonometric polynomials, rectangular spectral support bounds, finite Fourier
  expansion, and stability of rectangular partial sums above the spectral cutoff.
* `Papers.arxiv_2606_12920.periodicLpNorm`, `Papers.arxiv_2606_12920.periodicLpModulus`,
  `Papers.arxiv_2606_12920.periodicLpModulus_nat_mul_le`, `Papers.arxiv_2606_12920.iterLog1`,
  `Papers.arxiv_2606_12920.iterLog2`, `Papers.arxiv_2606_12920.iterLog3`,
  `Papers.arxiv_2606_12920.pringsheimMin`, `Papers.arxiv_2606_12920.comap_pringsheimMin_atTop_eq`,
  `Papers.arxiv_2606_12920.tendsto_pringsheim_iff`: real-valued $L^p(\mathbb{T}^d)$ norms, the
  $L^p$ modulus of continuity $\omega(\delta, f)_p$ and its integer-scale subadditivity, the
  iterated logarithms $\Lambda_1, \Lambda_2, \Lambda_3$, and the Pringsheim convergence filter
  equivalence.

## Source correspondence

* Section 1 (`\eqref{eq:Lambda-definitions}`): `Papers.arxiv_2606_12920.iterLog1`,
  `Papers.arxiv_2606_12920.iterLog2`, `Papers.arxiv_2606_12920.iterLog3`,
  `Papers.arxiv_2606_12920.log_two_le_iterLog1`, `Papers.arxiv_2606_12920.iterLog1_pos`,
  `Papers.arxiv_2606_12920.one_lt_iterLog2`, `Papers.arxiv_2606_12920.one_lt_iterLog3`,
  `Papers.arxiv_2606_12920.half_mul_log_exp_one_add_iterLog2_le_iterLog3`,
  `Papers.arxiv_2606_12920.iterLog3_le_log_exp_one_add_iterLog2`,
  `Papers.arxiv_2606_12920.pringsheimMin`, `Papers.arxiv_2606_12920.comap_pringsheimMin_atTop_eq`,
  `Papers.arxiv_2606_12920.tendsto_pringsheim_iff`.
* Section 2 (`\eqref{eq:rectangular-sum}`, `\eqref{eq:modulus}`):
  `Papers.arxiv_2606_12920.PeriodicTorus`, `Papers.arxiv_2606_12920.periodicTorusHaar`,
  `Papers.arxiv_2606_12920.multiFourier`, `Papers.arxiv_2606_12920.multiFourierCoeff`,
  `Papers.arxiv_2606_12920.rectFreqBox`, `Papers.arxiv_2606_12920.rectPartialSum`,
  `Papers.arxiv_2606_12920.multiCircleConv`, `Papers.arxiv_2606_12920.rectDirichletKernel`,
  `Papers.arxiv_2606_12920.rectPartialSum_eq_multiCircleConv`,
  `Papers.arxiv_2606_12920.IsMultiTrigPoly`, `Papers.arxiv_2606_12920.HasRectSpectrumLe`,
  `Papers.arxiv_2606_12920.periodicLpNorm`, `Papers.arxiv_2606_12920.periodicLpModulus`,
  `Papers.arxiv_2606_12920.periodicLpModulus_nat_mul_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric
open scoped ComplexConjugate Convolution ENNReal Finset Topology

namespace Papers.arxiv_2606_12920

open AddCircle

/-! ### 1. Periodic Torus Carrier, Haar Probability Measure, and Torus Norm -/

/-- Positivity fact `0 < 2 * Real.pi` for the standard `2π`-period of `AddCircle (2 * Real.pi)`. -/
instance instFactTwoPiPosPeriodicTorus : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The `d`-dimensional `2π`-periodic torus `(ℝ / 2πℤ)^d = Fin d → AddCircle (2 * Real.pi)`. -/
abbrev PeriodicTorus (d : ℕ) : Type := Fin d → AddCircle (2 * Real.pi)

/-- Normalized Haar probability measure `dm_d(x) = (2π)^{-d} dx` on `PeriodicTorus d`. -/
def periodicTorusHaar (d : ℕ) : Measure (PeriodicTorus d) :=
  Measure.pi fun _ : Fin d ↦ haarAddCircle

/-- Definitional formula for `AddCircle.periodicTorusHaar`. -/
theorem periodicTorusHaar_def (d : ℕ) :
    periodicTorusHaar d = Measure.pi fun _ : Fin d ↦ haarAddCircle := by rfl

/-- `periodicTorusHaar d` is a probability measure on `PeriodicTorus d` (hence `SigmaFinite`). -/
instance instIsProbabilityMeasurePeriodicTorusHaar (d : ℕ) :
    IsProbabilityMeasure (periodicTorusHaar d) := by
  rw [periodicTorusHaar_def]; infer_instance

/-- Left translation invariance of `periodicTorusHaar d` on `PeriodicTorus d`. -/
instance instIsAddLeftInvariantPeriodicTorusHaar (d : ℕ) :
    (periodicTorusHaar d).IsAddLeftInvariant where
  map_add_left_eq_self g := by
    rw [periodicTorusHaar_def]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : (g + ·) ⁻¹' Set.univ.pi s = Set.univ.pi fun j : Fin d ↦ (g j + ·) ⁻¹' s j := by
      ext x; simp
    rw [Measure.map_apply (measurable_const_add g) (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Measure.map_apply (measurable_const_add (g j)) (hs j), map_add_left_eq_self]

/-- Right translation invariance of `periodicTorusHaar d` on `PeriodicTorus d`. -/
instance instIsAddRightInvariantPeriodicTorusHaar (d : ℕ) :
    (periodicTorusHaar d).IsAddRightInvariant where
  map_add_right_eq_self g := by
    have hcomm : (· + g : PeriodicTorus d → PeriodicTorus d) = (g + ·) :=
      funext fun x ↦ add_comm x g
    rw [hcomm, map_add_left_eq_self]

/-- Negation invariance of `periodicTorusHaar d` on `PeriodicTorus d`. -/
instance instIsNegInvariantPeriodicTorusHaar (d : ℕ) :
    (periodicTorusHaar d).IsNegInvariant where
  neg_eq_self := by
    rw [periodicTorusHaar_def, Measure.neg_def]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : Neg.neg ⁻¹' Set.univ.pi s = Set.univ.pi fun j : Fin d ↦ Neg.neg ⁻¹' s j := by
      ext x; simp
    rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Measure.map_apply measurable_neg (hs j), Measure.map_neg_eq_self]

/-- Separable products of Haar-integrable coordinate functions are integrable on
`PeriodicTorus d`. -/
theorem integrable_periodicTorusHaar_fintype_prod {𝕜 : Type*} [NormedCommRing 𝕜] {d : ℕ}
    {g : Fin d → AddCircle (2 * Real.pi) → 𝕜} (hg : ∀ j : Fin d, Integrable (g j) haarAddCircle) :
    Integrable (fun x : PeriodicTorus d ↦ ∏ j : Fin d, g j (x j)) (periodicTorusHaar d) := by
  rw [periodicTorusHaar_def]; exact Integrable.fintype_prod hg

/-- Fubini product formula on `PeriodicTorus d` for separable coordinate products. -/
theorem integral_periodicTorusHaar_fintype_prod {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (g : Fin d → AddCircle (2 * Real.pi) → 𝕜) :
    ∫ x : PeriodicTorus d, (∏ j : Fin d, g j (x j)) ∂periodicTorusHaar d =
      ∏ j : Fin d, ∫ t : AddCircle (2 * Real.pi), g j t ∂haarAddCircle := by
  rw [periodicTorusHaar_def, MeasureTheory.integral_fintype_prod_eq_prod]

/-- Every `t : AddCircle (2 * Real.pi)` lifts to `u ∈ [-π, π]` with `(u : AddCircle (2 * π)) = t`,
`|u| = ‖t‖`, and `|u| ≤ π`. -/
theorem exists_real_lift_norm_addCircle_two_pi (t : AddCircle (2 * Real.pi)) :
    ∃ u : ℝ, (u : AddCircle (2 * Real.pi)) = t ∧ |u| = ‖t‖ ∧ |u| ≤ Real.pi := by
  obtain ⟨u, hu_coe, hu_abs, hu_le⟩ := exists_coe_eq_and_abs_eq_norm t
  exact ⟨u, hu_coe, hu_abs, hu_le.trans_eq (by ring)⟩

/-- On `AddCircle (2 * Real.pi)`, `‖t‖ = dist(t, 2πℤ) ≤ π`. -/
theorem norm_addCircle_two_pi_le_pi (t : AddCircle (2 * Real.pi)) : ‖t‖ ≤ Real.pi := by
  obtain ⟨u, -, hu_abs, hu_le⟩ := exists_real_lift_norm_addCircle_two_pi t
  exact hu_abs ▸ hu_le

/-- Each coordinate norm `‖h j‖` is at most the torus sup-norm `‖h‖` on `PeriodicTorus d`. -/
theorem norm_coord_le_norm_periodicTorus {d : ℕ} (h : PeriodicTorus d) (j : Fin d) :
    ‖h j‖ ≤ ‖h‖ :=
  norm_le_pi_norm h j

/-- For `1 ≤ d`, `‖h‖ = max_{1 ≤ j ≤ d} |h_j|_𝕋` on `PeriodicTorus d`. -/
theorem norm_periodicTorus_eq_sup {d : ℕ} (hd : 1 ≤ d) (h : PeriodicTorus d) :
    ‖h‖ = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun j ↦ ‖h j‖ := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  rw [Pi.norm_def, ← Finset.sup'_eq_sup hne (fun j : Fin d ↦ ‖h j‖₊),
    Finset.apply_sup'_eq_sup'_comp hne (fun r : NNReal ↦ (r : ℝ)) fun _ _ ↦ NNReal.coe_max _ _]
  rfl

/-! ### 2. Multidimensional Characters, Fourier Coefficients, and Rectangular Partial Sums -/

private lemma continuous_finset_prod_apply {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℂ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x : α ↦ ∏ i ∈ s, g i x := by
  have h := Finset.prod_induction g Continuous (fun _ _ ↦ Continuous.mul) continuous_const hg
  have heq : (∏ i ∈ s, g i) = fun x : α ↦ ∏ i ∈ s, g i x :=
    funext fun x ↦ Finset.prod_apply x s g
  rwa [heq] at h

private lemma continuous_finset_sum_apply {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℂ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x : α ↦ ∑ i ∈ s, g i x := by
  have h := Finset.sum_induction g Continuous (fun _ _ ↦ Continuous.add) continuous_const hg
  have heq : (∑ i ∈ s, g i) = fun x : α ↦ ∑ i ∈ s, g i x :=
    funext fun x ↦ Finset.sum_apply x s g
  rwa [heq] at h

/-- Multidimensional Fourier character `e_k(x) = ∏_{j=1}^d e_{k_j}(x_j) = e^{i k · x}` on
`PeriodicTorus d`. -/
def multiFourier {d : ℕ} (k : Fin d → ℤ) (x : PeriodicTorus d) : ℂ :=
  ∏ j : Fin d, fourier (k j) (x j)

/-- Function-level definitional formula for `AddCircle.multiFourier`. -/
theorem multiFourier_def {d : ℕ} (k : Fin d → ℤ) :
    multiFourier k = fun x : PeriodicTorus d ↦ ∏ j : Fin d, fourier (k j) (x j) := by rfl

@[simp, grind =]
theorem multiFourier_apply {d : ℕ} (k : Fin d → ℤ) (x : PeriodicTorus d) :
    multiFourier k x = ∏ j : Fin d, fourier (k j) (x j) := by rfl

/-- The zero-frequency character `multiFourier 0` is identically `1`. -/
theorem multiFourier_zero {d : ℕ} (x : PeriodicTorus d) :
    multiFourier (0 : Fin d → ℤ) x = 1 := by simp [multiFourier]

/-- Frequency addition law `e_{k + m}(x) = e_k(x) e_m(x)`. -/
theorem multiFourier_add {d : ℕ} (k m : Fin d → ℤ) (x : PeriodicTorus d) :
    multiFourier (k + m) x = multiFourier k x * multiFourier m x := by
  simp only [multiFourier_apply, Pi.add_apply, fourier_add, Finset.prod_mul_distrib]

/-- Spatial addition law `e_k(x + y) = e_k(x) e_k(y)`. -/
theorem multiFourier_map_add {d : ℕ} (k : Fin d → ℤ) (x y : PeriodicTorus d) :
    multiFourier k (x + y) = multiFourier k x * multiFourier k y := by
  rw [multiFourier_apply, multiFourier_apply, multiFourier_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Pi.add_apply, ← TauCeti.fourierAddChar_apply, AddChar.map_add_eq_mul,
    TauCeti.fourierAddChar_apply, TauCeti.fourierAddChar_apply]

/-- Spatial subtraction law `e_k(x - y) = e_k(x) e_{-k}(y)`. -/
theorem multiFourier_sub_right {d : ℕ} (k : Fin d → ℤ) (x y : PeriodicTorus d) :
    multiFourier k (x - y) = multiFourier k x * multiFourier (-k) y := by
  rw [sub_eq_add_neg, multiFourier_map_add]
  congr 1
  simp only [multiFourier_apply, Pi.neg_apply, fourier_apply, smul_neg, neg_smul]

/-- Conjugation law `e_{-k}(x) = conj (e_k(x))`. -/
theorem multiFourier_neg {d : ℕ} (k : Fin d → ℤ) (x : PeriodicTorus d) :
    multiFourier (-k) x = conj (multiFourier k x) := by
  simp only [multiFourier_apply, Pi.neg_apply, map_prod, fourier_neg]

/-- Every multidimensional Fourier character has unit modulus `‖e_k(x)‖ = 1`. -/
theorem norm_multiFourier {d : ℕ} (k : Fin d → ℤ) (x : PeriodicTorus d) :
    ‖multiFourier k x‖ = 1 := by simp [multiFourier_apply, fourier_apply]

/-- Continuity of `multiFourier k` on `PeriodicTorus d`. -/
@[fun_prop]
theorem continuous_multiFourier {d : ℕ} (k : Fin d → ℤ) :
    Continuous (multiFourier (d := d) k) := by
  rw [multiFourier_def]
  exact continuous_finset_prod_apply _ _ fun j _ ↦
    (fourier (k j)).continuous.comp (continuous_apply j)

/-- Real-angle evaluation `e_k(θ mod 2π) = exp(i ∑_{j=1}^d k_j θ_j)`. -/
theorem multiFourier_coe_eq_exp {d : ℕ} (k : Fin d → ℤ) (θ : Fin d → ℝ) :
    multiFourier k (fun j ↦ (θ j : AddCircle (2 * Real.pi))) =
      Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (θ j : ℂ)) := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [multiFourier_apply, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fourier_coe_apply]; congr 1
  push_cast at h2pi ⊢; field_simp [h2pi]

/-- **Orthonormality of multidimensional Fourier characters** on `PeriodicTorus d`. -/
theorem integral_multiFourier_mul_multiFourier_neg {d : ℕ} (k m : Fin d → ℤ) :
    ∫ x : PeriodicTorus d, multiFourier k x * multiFourier (-m) x ∂periodicTorusHaar d =
      if k = m then 1 else 0 := by
  have hprod : (fun x : PeriodicTorus d ↦ multiFourier k x * multiFourier (-m) x) =
      fun x ↦ ∏ j : Fin d, (fourier (k j) (x j) * fourier (-m j) (x j)) := by
    ext x; simp [multiFourier_apply, Finset.prod_mul_distrib]
  rw [hprod, integral_periodicTorusHaar_fintype_prod (fun j t ↦ fourier (k j) t * fourier (-m j) t)]
  have h1d (j : Fin d) :
      ∫ t : AddCircle (2 * Real.pi), fourier (k j) t * fourier (-m j) t ∂haarAddCircle =
        if k j = m j then 1 else 0 := by
    have hf := congr_fun (fourierCoeff_fourier (T := 2 * Real.pi) (k j)) (m j)
    rw [fourierCoeff, Pi.single_apply] at hf
    have heq : (fun t : AddCircle (2 * Real.pi) ↦ fourier (k j) t * fourier (-m j) t) =
        fun t ↦ fourier (-m j) t • fourier (k j) t := by ext t; simp [smul_eq_mul, mul_comm]
    rw [heq, hf]
    by_cases hjm : m j = k j
    · simp [hjm]
    · simp [hjm, Ne.symm hjm]
  simp_rw [h1d]
  by_cases hkm : k = m
  · subst hkm; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hkm
    rw [ite_eq_right hkm]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- The `k`-th multidimensional Fourier coefficient
`f̂(k) = ∫_{𝕋^d} f(x) e^{-i k · x} dm_d(x)`. -/
def multiFourierCoeff {d : ℕ} (f : PeriodicTorus d → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∫ x : PeriodicTorus d, f x * multiFourier (-k) x ∂periodicTorusHaar d

/-- Definitional formula for `AddCircle.multiFourierCoeff`. -/
theorem multiFourierCoeff_def {d : ℕ} (f : PeriodicTorus d → ℂ) (k : Fin d → ℤ) :
    multiFourierCoeff f k =
      ∫ x : PeriodicTorus d, f x * multiFourier (-k) x ∂periodicTorusHaar d := by rfl

/-- Multiplying an integrable function by `multiFourier m` preserves integrability. -/
theorem integrable_mul_multiFourier {d : ℕ} {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (m : Fin d → ℤ) :
    Integrable (fun x : PeriodicTorus d ↦ f x * multiFourier m x) (periodicTorusHaar d) := by
  have heq : (fun x : PeriodicTorus d ↦ f x * multiFourier m x) =
      fun x ↦ multiFourier m x • f x := by ext x; simp [smul_eq_mul, mul_comm]
  rw [heq]
  exact hf.bdd_smul 1 (continuous_multiFourier m).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (norm_multiFourier m x).le)

/-- Fourier coefficients of the zero function vanish. -/
theorem multiFourierCoeff_zero {d : ℕ} (k : Fin d → ℤ) :
    multiFourierCoeff (0 : PeriodicTorus d → ℂ) k = 0 := by simp [multiFourierCoeff]

/-- Additivity of `multiFourierCoeff` for integrable functions on `PeriodicTorus d`. -/
theorem multiFourierCoeff_add {d : ℕ} {f g : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (hg : Integrable g (periodicTorusHaar d))
    (k : Fin d → ℤ) :
    multiFourierCoeff (f + g) k = multiFourierCoeff f k + multiFourierCoeff g k := by
  simp only [multiFourierCoeff_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_multiFourier hf (-k)) (integrable_mul_multiFourier hg (-k))

/-- Negation linearity of `multiFourierCoeff`. -/
theorem multiFourierCoeff_neg {d : ℕ} (f : PeriodicTorus d → ℂ) (k : Fin d → ℤ) :
    multiFourierCoeff (-f) k = -multiFourierCoeff f k := by
  simp only [multiFourierCoeff_def, Pi.neg_apply, neg_mul, integral_neg]

/-- Subtractivity of `multiFourierCoeff` for integrable functions on `PeriodicTorus d`. -/
theorem multiFourierCoeff_sub {d : ℕ} {f g : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (hg : Integrable g (periodicTorusHaar d))
    (k : Fin d → ℤ) :
    multiFourierCoeff (f - g) k = multiFourierCoeff f k - multiFourierCoeff g k := by
  simp only [multiFourierCoeff_def, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_mul_multiFourier hf (-k)) (integrable_mul_multiFourier hg (-k))

/-- Scalar homogeneity of `multiFourierCoeff` for `c • f`. -/
theorem multiFourierCoeff_const_smul {d : ℕ} (c : ℂ) (f : PeriodicTorus d → ℂ) (k : Fin d → ℤ) :
    multiFourierCoeff (c • f) k = c * multiFourierCoeff f k := by
  simp only [multiFourierCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Finite-sum linearity of `multiFourierCoeff` for integrable summands. -/
theorem multiFourierCoeff_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (F : ι → PeriodicTorus d → ℂ) (hF : ∀ i ∈ s, Integrable (F i) (periodicTorusHaar d))
    (k : Fin d → ℤ) :
    multiFourierCoeff (fun x ↦ ∑ i ∈ s, F i x) k = ∑ i ∈ s, multiFourierCoeff (F i) k := by
  simp only [multiFourierCoeff_def, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ integrable_mul_multiFourier (hF i hi) (-k)

/-- Almost-everywhere congruence invariance of `multiFourierCoeff`. -/
theorem multiFourierCoeff_congr_ae {d : ℕ} {f g : PeriodicTorus d → ℂ}
    (hfg : f =ᵐ[periodicTorusHaar d] g) (k : Fin d → ℤ) :
    multiFourierCoeff f k = multiFourierCoeff g k :=
  integral_congr_ae (hfg.mono fun _ hx ↦ by simp [hx])

/-- Uniform `L¹` bound `‖f̂(k)‖ ≤ ∫_{𝕋^d} ‖f(x)‖ dm_d(x)` on Fourier coefficients. -/
theorem norm_multiFourierCoeff_le_integral_norm {d : ℕ} (f : PeriodicTorus d → ℂ)
    (k : Fin d → ℤ) :
    ‖multiFourierCoeff f k‖ ≤ ∫ x : PeriodicTorus d, ‖f x‖ ∂periodicTorusHaar d := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall ?_))
  intro x; dsimp only; rw [norm_mul, norm_multiFourier, mul_one]

/-- Exact Fourier coefficients of a multidimensional character `multiFourier m`. -/
theorem multiFourierCoeff_multiFourier {d : ℕ} (m k : Fin d → ℤ) :
    multiFourierCoeff (multiFourier m) k = if m = k then 1 else 0 :=
  integral_multiFourier_mul_multiFourier_neg m k

private lemma memLp_of_continuous_periodicTorus {d : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : Continuous P) (p : ℝ≥0∞) : MemLp P p (periodicTorusHaar d) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuousOn
  exact (memLp_top_of_bound hP.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ hM x (Set.mem_univ x))).mono_exponent le_top

/-- **Finite Bessel's inequality** on `PeriodicTorus d`: for any finite frequency set
`S : Finset (Fin d → ℤ)` and `f ∈ L²(𝕋^d)`,
`∑ k ∈ S, ‖f̂(k)‖² ≤ ∫_{𝕋^d} ‖f(x)‖² dm_d(x)`. -/
theorem sum_norm_sq_multiFourierCoeff_le {d : ℕ} (S : Finset (Fin d → ℤ))
    {f : PeriodicTorus d → ℂ} (hf : MemLp f 2 (periodicTorusHaar d)) :
    ∑ k ∈ S, ‖multiFourierCoeff f k‖ ^ 2 ≤
      ∫ x : PeriodicTorus d, ‖f x‖ ^ 2 ∂periodicTorusHaar d := by
  set P : PeriodicTorus d → ℂ := fun x ↦ ∑ k ∈ S, multiFourierCoeff f k * multiFourier k x
  have hP_cont : Continuous P := continuous_finset_sum_apply S _ fun k _ ↦
    continuous_const.mul (continuous_multiFourier k)
  have hf_int : Integrable f (periodicTorusHaar d) := hf.integrable one_le_two
  have hf_sq : Integrable (fun x ↦ ‖f x‖ ^ 2) (periodicTorusHaar d) :=
    hf.integrable_norm_pow two_ne_zero
  have hP_sq : Integrable (fun x ↦ ‖P x‖ ^ 2) (periodicTorusHaar d) :=
    (memLp_of_continuous_periodicTorus hP_cont 2).integrable_norm_pow two_ne_zero
  have hcross_int : Integrable (fun x ↦ f x * conj (P x)) (periodicTorusHaar d) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
    refine (hf_int.norm.mul_const M).mono'
      (hf.aestronglyMeasurable.mul (Complex.continuous_conj.comp hP_cont).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hM x (Set.mem_univ x)) (norm_nonneg _)
  have hcross_eval : ∫ x, f x * conj (P x) ∂periodicTorusHaar d =
      ∑ k ∈ S, ((‖multiFourierCoeff f k‖ ^ 2 : ℝ) : ℂ) := by
    have hexp (x : PeriodicTorus d) : f x * conj (P x) =
        ∑ k ∈ S, conj (multiFourierCoeff f k) * (f x * multiFourier (-k) x) := by
      simp only [P, map_sum, map_mul, ← multiFourier_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum S fun k _ ↦ (integrable_mul_multiFourier hf_int (-k)).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← multiFourierCoeff_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hre_cross : ∫ x, (f x * conj (P x)).re ∂periodicTorusHaar d =
      ∑ k ∈ S, ‖multiFourierCoeff f k‖ ^ 2 := by
    have hcomm : ∫ x, (f x * conj (P x)).re ∂periodicTorusHaar d =
        (∫ x, f x * conj (P x) ∂periodicTorusHaar d).re := by
      simpa using Complex.reCLM.integral_comp_comm hcross_int
    rw [hcomm, hcross_eval, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re _
  have hP_eval : ∫ x, ‖P x‖ ^ 2 ∂periodicTorusHaar d = ∑ k ∈ S, ‖multiFourierCoeff f k‖ ^ 2 := by
    have hP_re : (fun x : PeriodicTorus d ↦ ‖P x‖ ^ 2) = fun x ↦ (P x * conj (P x)).re := by
      ext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hPP_int : Integrable (fun x ↦ P x * conj (P x)) (periodicTorusHaar d) :=
      (hP_cont.mul (Complex.continuous_conj.comp hP_cont)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hcomm : ∫ x, (P x * conj (P x)).re ∂periodicTorusHaar d =
        (∫ x, P x * conj (P x) ∂periodicTorusHaar d).re := by
      simpa using Complex.reCLM.integral_comp_comm hPP_int
    rw [hP_re, hcomm]
    have hexp : (fun x : PeriodicTorus d ↦ P x * conj (P x)) =
        fun x ↦ ∑ k ∈ S, ∑ m ∈ S,
          (multiFourierCoeff f k * conj (multiFourierCoeff f m)) *
            (multiFourier k x * multiFourier (-m) x) := by
      ext x; simp only [P, map_sum, map_mul, ← multiFourier_neg]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have hint_km (k m : Fin d → ℤ) : Integrable (fun x ↦
        (multiFourierCoeff f k * conj (multiFourierCoeff f m)) *
          (multiFourier k x * multiFourier (-m) x)) (periodicTorusHaar d) :=
      (((continuous_multiFourier k).mul (continuous_multiFourier (-m)))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
    rw [hexp, integral_finsetSum S fun k _ ↦
      (continuous_finset_sum_apply S
        (fun m x ↦ (multiFourierCoeff f k * conj (multiFourierCoeff f m)) *
          (multiFourier k x * multiFourier (-m) x))
        fun m _ ↦ continuous_const.mul
          ((continuous_multiFourier k).mul (continuous_multiFourier (-m))))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)]
    have hinner (k : Fin d → ℤ) (hk : k ∈ S) :
        ∫ x, (∑ m ∈ S, (multiFourierCoeff f k * conj (multiFourierCoeff f m)) *
          (multiFourier k x * multiFourier (-m) x)) ∂periodicTorusHaar d =
            ((‖multiFourierCoeff f k‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_finsetSum S fun m _ ↦ hint_km k m]
      simp_rw [integral_const_mul, integral_multiFourier_mul_multiFourier_neg]
      rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm]) (fun h ↦ absurd hk h)]
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Finset.sum_congr rfl hinner, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re _
  have hpoint (x : PeriodicTorus d) :
      ‖f x - P x‖ ^ 2 = (‖f x‖ ^ 2 - 2 * (f x * conj (P x)).re) + ‖P x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  have hnonneg : 0 ≤ ∫ x, ‖f x - P x‖ ^ 2 ∂periodicTorusHaar d :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hre_int : Integrable (fun x ↦ (f x * conj (P x)).re) (periodicTorusHaar d) :=
    Complex.reCLM.integrable_comp hcross_int
  have hsplit : ∫ x, ‖f x - P x‖ ^ 2 ∂periodicTorusHaar d =
      (∫ x, ‖f x‖ ^ 2 ∂periodicTorusHaar d) -
        2 * (∫ x, (f x * conj (P x)).re ∂periodicTorusHaar d) +
          ∫ x, ‖P x‖ ^ 2 ∂periodicTorusHaar d := by
    simp_rw [hpoint]
    rw [integral_add (f := fun x ↦ ‖f x‖ ^ 2 - 2 * (f x * conj (P x)).re) (g := fun x ↦ ‖P x‖ ^ 2)
      (hf_sq.sub (hre_int.const_mul 2)) hP_sq,
      integral_sub (f := fun x ↦ ‖f x‖ ^ 2) (g := fun x ↦ 2 * (f x * conj (P x)).re)
      hf_sq (hre_int.const_mul 2), integral_const_mul]
  linarith

/-- Symmetric rectangular frequency box `[-n_1, n_1] × ⋯ × [-n_d, n_d] ⊂ ℤ^d`. -/
def rectFreqBox {d : ℕ} (n : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j : Fin d ↦ Finset.Icc (-(n j : ℤ)) (n j : ℤ)

/-- Definitional formula for `AddCircle.rectFreqBox`. -/
theorem rectFreqBox_def {d : ℕ} (n : Fin d → ℕ) :
    rectFreqBox n = Fintype.piFinset fun j : Fin d ↦ Finset.Icc (-(n j : ℤ)) (n j : ℤ) := by rfl

@[simp, grind =]
theorem mem_rectFreqBox {d : ℕ} {n : Fin d → ℕ} {k : Fin d → ℤ} :
    k ∈ rectFreqBox n ↔ ∀ j : Fin d, |k j| ≤ (n j : ℤ) := by
  rw [rectFreqBox_def, Fintype.mem_piFinset]; simp only [Finset.mem_Icc, abs_le]

/-- Cardinality `#(rectFreqBox n) = ∏_{j=1}^d (2 n_j + 1)`. -/
theorem card_rectFreqBox {d : ℕ} (n : Fin d → ℕ) :
    (rectFreqBox n).card = ∏ j : Fin d, (2 * n j + 1) := by
  rw [rectFreqBox_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.card_Icc]; omega

/-- Coordinatewise monotonicity of `rectFreqBox`. -/
theorem rectFreqBox_mono {d : ℕ} {m n : Fin d → ℕ} (hmn : ∀ j : Fin d, m j ≤ n j) :
    rectFreqBox m ⊆ rectFreqBox n := by
  intro k hk; rw [mem_rectFreqBox] at hk ⊢
  exact fun j ↦ (hk j).trans (Nat.cast_le.mpr (hmn j))

/-- Symmetric rectangular Fourier partial sum
`S_n f(x) = ∑_{|k_1| ≤ n_1} ⋯ ∑_{|k_d| ≤ n_d} f̂(k) e^{i k · x}` on `PeriodicTorus d`. -/
def rectPartialSum {d : ℕ} (n : Fin d → ℕ) (f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) : ℂ :=
  ∑ k ∈ rectFreqBox n, multiFourierCoeff f k * multiFourier k x

/-- Function-level definitional formula for `AddCircle.rectPartialSum`. -/
theorem rectPartialSum_def {d : ℕ} (n : Fin d → ℕ) (f : PeriodicTorus d → ℂ) :
    rectPartialSum n f = fun x : PeriodicTorus d ↦
      ∑ k ∈ rectFreqBox n, multiFourierCoeff f k * multiFourier k x := by rfl

@[simp, grind =]
theorem rectPartialSum_apply {d : ℕ} (n : Fin d → ℕ) (f : PeriodicTorus d → ℂ)
    (x : PeriodicTorus d) :
    rectPartialSum n f x = ∑ k ∈ rectFreqBox n, multiFourierCoeff f k * multiFourier k x := by rfl

/-- Continuity of `rectPartialSum n f` on `PeriodicTorus d`. -/
@[fun_prop]
theorem continuous_rectPartialSum {d : ℕ} (n : Fin d → ℕ) (f : PeriodicTorus d → ℂ) :
    Continuous (rectPartialSum n f) := by
  rw [rectPartialSum_def]
  exact continuous_finset_sum_apply _ _ fun k _ ↦ continuous_const.mul (continuous_multiFourier k)

/-- Rectangular partial sums of the zero function vanish identically. -/
theorem rectPartialSum_zero {d : ℕ} (n : Fin d → ℕ) (x : PeriodicTorus d) :
    rectPartialSum n (0 : PeriodicTorus d → ℂ) x = 0 := by
  simp [rectPartialSum_apply, multiFourierCoeff_zero]

/-- Additivity of `rectPartialSum` for integrable functions on `PeriodicTorus d`. -/
theorem rectPartialSum_add {d : ℕ} (n : Fin d → ℕ) {f g : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (hg : Integrable g (periodicTorusHaar d))
    (x : PeriodicTorus d) :
    rectPartialSum n (f + g) x = rectPartialSum n f x + rectPartialSum n g x := by
  simp only [rectPartialSum_apply, multiFourierCoeff_add hf hg, add_mul, Finset.sum_add_distrib]

/-- Negation linearity of `rectPartialSum`. -/
theorem rectPartialSum_neg {d : ℕ} (n : Fin d → ℕ) (f : PeriodicTorus d → ℂ)
    (x : PeriodicTorus d) :
    rectPartialSum n (-f) x = -rectPartialSum n f x := by
  simp only [rectPartialSum_apply, multiFourierCoeff_neg, neg_mul, Finset.sum_neg_distrib]

/-- Subtractivity of `rectPartialSum` for integrable functions on `PeriodicTorus d`. -/
theorem rectPartialSum_sub {d : ℕ} (n : Fin d → ℕ) {f g : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (hg : Integrable g (periodicTorusHaar d))
    (x : PeriodicTorus d) :
    rectPartialSum n (f - g) x = rectPartialSum n f x - rectPartialSum n g x := by
  simp only [rectPartialSum_apply, multiFourierCoeff_sub hf hg, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `rectPartialSum` for `c • f`. -/
theorem rectPartialSum_const_smul {d : ℕ} (n : Fin d → ℕ) (c : ℂ) (f : PeriodicTorus d → ℂ)
    (x : PeriodicTorus d) :
    rectPartialSum n (c • f) x = c * rectPartialSum n f x := by
  simp only [rectPartialSum_apply, multiFourierCoeff_const_smul, mul_assoc, Finset.mul_sum]

/-- Finite-sum linearity of `rectPartialSum` for integrable summands. -/
theorem rectPartialSum_finset_sum {ι : Type*} {d : ℕ} (n : Fin d → ℕ) (s : Finset ι)
    (F : ι → PeriodicTorus d → ℂ) (hF : ∀ i ∈ s, Integrable (F i) (periodicTorusHaar d))
    (x : PeriodicTorus d) :
    rectPartialSum n (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, rectPartialSum n (F i) x := by
  simp only [rectPartialSum_apply, multiFourierCoeff_finset_sum s F hF, Finset.sum_mul]
  exact Finset.sum_comm

/-- Almost-everywhere congruence invariance of `rectPartialSum`. -/
theorem rectPartialSum_congr_ae {d : ℕ} (n : Fin d → ℕ) {f g : PeriodicTorus d → ℂ}
    (hfg : f =ᵐ[periodicTorusHaar d] g) :
    rectPartialSum n f = rectPartialSum n g := by
  ext x; simp only [rectPartialSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [multiFourierCoeff_congr_ae hfg k]

/-- Action of `rectPartialSum n` on a single Fourier character `multiFourier m`. -/
theorem rectPartialSum_multiFourier {d : ℕ} (n : Fin d → ℕ) (m : Fin d → ℤ)
    (x : PeriodicTorus d) :
    rectPartialSum n (multiFourier m) x = if m ∈ rectFreqBox n then multiFourier m x else 0 := by
  rw [rectPartialSum_apply]; simp_rw [multiFourierCoeff_multiFourier]
  by_cases hm : m ∈ rectFreqBox n
  · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm.symm]) (fun h ↦ absurd hm h)]
    simp [hm]
  · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show m ≠ k from fun h ↦ hm (h ▸ hk)],
      ite_eq_right hm]

/-- Pointwise `L¹` continuity bound
`‖S_n f(x)‖ ≤ #(rectFreqBox n) * ∫_{𝕋^d} ‖f(y)‖ dm_d(y)` for fixed `n`. -/
theorem norm_rectPartialSum_le_card_mul_integral_norm {d : ℕ} (n : Fin d → ℕ)
    (f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) :
    ‖rectPartialSum n f x‖ ≤
      (rectFreqBox n).card * ∫ y : PeriodicTorus d, ‖f y‖ ∂periodicTorusHaar d := by
  rw [rectPartialSum_apply]
  calc
    ‖∑ k ∈ rectFreqBox n, multiFourierCoeff f k * multiFourier k x‖
        ≤ ∑ k ∈ rectFreqBox n, ‖multiFourierCoeff f k * multiFourier k x‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ rectFreqBox n, ∫ y : PeriodicTorus d, ‖f y‖ ∂periodicTorusHaar d := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_multiFourier, mul_one]
        exact norm_multiFourierCoeff_le_integral_norm f k
    _ = (rectFreqBox n).card * ∫ y : PeriodicTorus d, ‖f y‖ ∂periodicTorusHaar d := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ### 3. Torus Convolution, Product Dirichlet Kernel, and Trigonometric Polynomials -/

/-- Periodic convolution `(K * f)(x) = ∫_{𝕋^d} K(y) f(x - y) dm_d(y)` on `PeriodicTorus d`. -/
def multiCircleConv {d : ℕ} (K f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) : ℂ :=
  ∫ y : PeriodicTorus d, K y * f (x - y) ∂periodicTorusHaar d

/-- Function-level definitional formula for `AddCircle.multiCircleConv`. -/
theorem multiCircleConv_def {d : ℕ} (K f : PeriodicTorus d → ℂ) :
    multiCircleConv K f = fun x : PeriodicTorus d ↦
      ∫ y : PeriodicTorus d, K y * f (x - y) ∂periodicTorusHaar d := by rfl

@[simp, grind =]
theorem multiCircleConv_apply {d : ℕ} (K f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) :
    multiCircleConv K f x = ∫ y : PeriodicTorus d, K y * f (x - y) ∂periodicTorusHaar d := by rfl

/-- `multiCircleConv` agrees with `MeasureTheory.convolution` for `ContinuousLinearMap.mul ℂ ℂ`
and `periodicTorusHaar d`. -/
theorem multiCircleConv_eq_convolution {d : ℕ} (K f : PeriodicTorus d → ℂ) :
    multiCircleConv K f = (K ⋆[ContinuousLinearMap.mul ℂ ℂ, periodicTorusHaar d] f) := by rfl

/-- Symmetric change-of-variables formula `(K * f)(x) = ∫_{𝕋^d} K(x - y) f(y) dm_d(y)`. -/
theorem multiCircleConv_eq_swap {d : ℕ} (K f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) :
    multiCircleConv K f x = ∫ y : PeriodicTorus d, K (x - y) * f y ∂periodicTorusHaar d := by
  rw [multiCircleConv_apply,
    ← integral_sub_left_eq_self (fun y ↦ K (x - y) * f y) (periodicTorusHaar d) x]
  simp

/-- Commutativity of scalar periodic convolution on `PeriodicTorus d`. -/
theorem multiCircleConv_comm {d : ℕ} (K f : PeriodicTorus d → ℂ) :
    multiCircleConv K f = multiCircleConv f K := by
  ext x; rw [multiCircleConv_eq_swap, multiCircleConv_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Integrability of `multiCircleConv K f` for integrable `K` and `f` on `PeriodicTorus d`. -/
theorem integrable_multiCircleConv {d : ℕ} {K f : PeriodicTorus d → ℂ}
    (hK : Integrable K (periodicTorusHaar d)) (hf : Integrable f (periodicTorusHaar d)) :
    Integrable (multiCircleConv K f) (periodicTorusHaar d) := by
  rw [multiCircleConv_eq_convolution]
  exact hK.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf

/-- **Young's $L^1$-$L^p$ convolution inequality** on `PeriodicTorus d` for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_multiCircleConv_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {K f : PeriodicTorus d → ℂ} (hK : AEStronglyMeasurable K (periodicTorusHaar d))
    (hf : AEStronglyMeasurable f (periodicTorusHaar d)) :
    eLpNorm (multiCircleConv K f) p (periodicTorusHaar d) ≤
      eLpNorm K 1 (periodicTorusHaar d) * eLpNorm f p (periodicTorusHaar d) := by
  have hmul : ContinuousLinearMap.mul ℂ ℂ = ContinuousLinearMap.lsmul ℂ ℂ := rfl
  rw [multiCircleConv_eq_convolution, hmul]
  calc
    eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℂ ℂ, periodicTorusHaar d] f) p (periodicTorusHaar d)
        ≤ ‖ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)‖ₑ *
            eLpNorm K 1 (periodicTorusHaar d) * eLpNorm f p (periodicTorusHaar d) :=
          MeasureTheory.eLpNorm_convolution_le _ hK hf hp
    _ ≤ 1 * eLpNorm K 1 (periodicTorusHaar d) * eLpNorm f p (periodicTorusHaar d) :=
          mul_le_mul' (mul_le_mul' ContinuousLinearMap.opENorm_lsmul_le le_rfl) le_rfl
    _ = eLpNorm K 1 (periodicTorusHaar d) * eLpNorm f p (periodicTorusHaar d) := by simp

/-- **Fourier convolution theorem** on `PeriodicTorus d` for integrable `K` and `f`. -/
theorem multiFourierCoeff_multiCircleConv {d : ℕ} {K f : PeriodicTorus d → ℂ}
    (hK : Integrable K (periodicTorusHaar d)) (hf : Integrable f (periodicTorusHaar d))
    (k : Fin d → ℤ) :
    multiFourierCoeff (multiCircleConv K f) k = multiFourierCoeff K k * multiFourierCoeff f k := by
  have hprod : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ K p.2 * f (p.1 - p.2))
      ((periodicTorusHaar d).prod (periodicTorusHaar d)) :=
    hK.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf
  have hprod_char : Integrable
      (fun p : PeriodicTorus d × PeriodicTorus d ↦
        (K p.2 * f (p.1 - p.2)) * multiFourier (-k) p.1)
      ((periodicTorusHaar d).prod (periodicTorusHaar d)) := by
    have heq : (fun p : PeriodicTorus d × PeriodicTorus d ↦
        (K p.2 * f (p.1 - p.2)) * multiFourier (-k) p.1) =
        fun p ↦ multiFourier (-k) p.1 • (K p.2 * f (p.1 - p.2)) := by
      ext p; simp [smul_eq_mul, mul_comm]
    rw [heq]
    exact hprod.bdd_smul 1 ((continuous_multiFourier (-k)).comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ (norm_multiFourier (-k) p.1).le)
  have hae_slice : ∀ᵐ x ∂periodicTorusHaar d,
      Integrable (fun y ↦ K y * f (x - y)) (periodicTorusHaar d) :=
    hK.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hf
  calc
    multiFourierCoeff (multiCircleConv K f) k
        = ∫ x, (∫ y, (K y * f (x - y)) * multiFourier (-k) x ∂periodicTorusHaar d)
            ∂periodicTorusHaar d :=
          integral_congr_ae (hae_slice.mono fun x _ ↦
            (integral_mul_const (multiFourier (-k) x) fun y ↦ K y * f (x - y)).symm)
    _ = ∫ y, (∫ x, (K y * f (x - y)) * multiFourier (-k) x ∂periodicTorusHaar d)
          ∂periodicTorusHaar d := integral_integral_swap hprod_char
    _ = ∫ y, (K y * multiFourier (-k) y) * multiFourierCoeff f k ∂periodicTorusHaar d := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have hshift (x : PeriodicTorus d) :
              (K y * f (x - y)) * multiFourier (-k) x =
                (K y * multiFourier (-k) y) * (f (x - y) * multiFourier (-k) (x - y)) := by
            conv_lhs => rw [← add_sub_cancel y x, multiFourier_map_add]
            rw [show y + (x - y) - y = x - y by abel]; ring
          simp_rw [hshift, integral_const_mul]
          rw [integral_sub_right_eq_self
            (μ := periodicTorusHaar d) (fun z ↦ f z * multiFourier (-k) z) y]
          rfl
    _ = multiFourierCoeff K k * multiFourierCoeff f k := by rw [integral_mul_const]; rfl

/-- Product rectangular Dirichlet kernel `D_n(x) = ∏_{j=1}^d D_{n_j}(x_j)` on `PeriodicTorus d`. -/
def rectDirichletKernel {d : ℕ} (n : Fin d → ℕ) (x : PeriodicTorus d) : ℂ :=
  ∏ j : Fin d, circleDirichletKernel (n j) (x j)

/-- Function-level definitional formula for `AddCircle.rectDirichletKernel`. -/
theorem rectDirichletKernel_def {d : ℕ} (n : Fin d → ℕ) :
    rectDirichletKernel n =
      fun x : PeriodicTorus d ↦ ∏ j : Fin d, circleDirichletKernel (n j) (x j) := by rfl

@[simp, grind =]
theorem rectDirichletKernel_apply {d : ℕ} (n : Fin d → ℕ) (x : PeriodicTorus d) :
    rectDirichletKernel n x = ∏ j : Fin d, circleDirichletKernel (n j) (x j) := by rfl

/-- Continuity of `rectDirichletKernel n` on `PeriodicTorus d`. -/
@[fun_prop]
theorem continuous_rectDirichletKernel {d : ℕ} (n : Fin d → ℕ) :
    Continuous (rectDirichletKernel n) := by
  rw [rectDirichletKernel_def]
  exact continuous_finset_prod_apply _ _ fun j _ ↦
    (continuous_circleDirichletKernel (n j)).comp (continuous_apply j)

/-- Expansion of `rectDirichletKernel n` as the sum of characters over `rectFreqBox n`. -/
theorem rectDirichletKernel_eq_sum_multiFourier {d : ℕ} (n : Fin d → ℕ) (x : PeriodicTorus d) :
    rectDirichletKernel n x = ∑ k ∈ rectFreqBox n, multiFourier k x := by
  rw [rectDirichletKernel_apply, rectFreqBox_def]
  simp_rw [fun j ↦ congr_fun (circleDirichletKernel_def (T := 2 * Real.pi) (n j)) (x j),
    multiFourier_apply]
  exact Finset.prod_univ_sum (fun j : Fin d ↦ Finset.Icc (-(n j : ℤ)) (n j))
    fun j m ↦ fourier m (x j)

/-- **Convolution representation of rectangular partial sums**: for every
`periodicTorusHaar d`-integrable `f`, `S_n f(x) = (D_n * f)(x)`. -/
theorem rectPartialSum_eq_multiCircleConv {d : ℕ} (n : Fin d → ℕ) {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (x : PeriodicTorus d) :
    rectPartialSum n f x = multiCircleConv (rectDirichletKernel n) f x := by
  rw [multiCircleConv_eq_swap]
  simp_rw [rectDirichletKernel_eq_sum_multiFourier, Finset.sum_mul]
  have hint (k : Fin d → ℤ) :
      Integrable (fun y ↦ multiFourier k (x - y) * f y) (periodicTorusHaar d) := by
    have heq : (fun y ↦ multiFourier k (x - y) * f y) =
        fun y ↦ multiFourier k x * (f y * multiFourier (-k) y) := by
      ext y; rw [multiFourier_sub_right]; ring
    rw [heq]; exact (integrable_mul_multiFourier hf (-k)).const_mul _
  rw [integral_finsetSum (rectFreqBox n) fun k _ ↦ hint k, rectPartialSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (fun y ↦ multiFourier k (x - y) * f y) =
      fun y ↦ (f y * multiFourier (-k) y) * multiFourier k x := by
    ext y; rw [multiFourier_sub_right]; ring
  simp_rw [heq]; rw [integral_mul_const, multiFourierCoeff_def]

/-- A function `P : PeriodicTorus d → ℂ` is a **multidimensional trigonometric polynomial** if it
is a finite linear combination of multidimensional Fourier characters `multiFourier k`. -/
def IsMultiTrigPoly {d : ℕ} (P : PeriodicTorus d → ℂ) : Prop :=
  ∃ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
    ∀ x : PeriodicTorus d, P x = ∑ k ∈ S, c k * multiFourier k x

/-- Definitional formula for `AddCircle.IsMultiTrigPoly`. -/
theorem isMultiTrigPoly_def {d : ℕ} (P : PeriodicTorus d → ℂ) :
    IsMultiTrigPoly P = ∃ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      ∀ x : PeriodicTorus d, P x = ∑ k ∈ S, c k * multiFourier k x := by rfl

/-- Unfolding equivalence for `AddCircle.IsMultiTrigPoly`. -/
theorem isMultiTrigPoly_iff {d : ℕ} {P : PeriodicTorus d → ℂ} :
    IsMultiTrigPoly P ↔ ∃ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      ∀ x : PeriodicTorus d, P x = ∑ k ∈ S, c k * multiFourier k x := by rfl

/-- The zero function is a trigonometric polynomial on `PeriodicTorus d`. -/
theorem isMultiTrigPoly_zero {d : ℕ} : IsMultiTrigPoly (0 : PeriodicTorus d → ℂ) :=
  ⟨∅, 0, fun _ ↦ by simp⟩

/-- Every character `multiFourier k` is a trigonometric polynomial on `PeriodicTorus d`. -/
theorem isMultiTrigPoly_multiFourier {d : ℕ} (k : Fin d → ℤ) :
    IsMultiTrigPoly (multiFourier (d := d) k) :=
  ⟨{k}, fun _ ↦ 1, fun _ ↦ by simp⟩

/-- Every rectangular partial sum `rectPartialSum n f` is a trigonometric polynomial. -/
theorem isMultiTrigPoly_rectPartialSum {d : ℕ} (n : Fin d → ℕ) (f : PeriodicTorus d → ℂ) :
    IsMultiTrigPoly (rectPartialSum n f) :=
  ⟨rectFreqBox n, multiFourierCoeff f, rectPartialSum_apply n f⟩

/-- Closure of `IsMultiTrigPoly` under addition. -/
theorem IsMultiTrigPoly.add {d : ℕ} {P Q : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) (hQ : IsMultiTrigPoly Q) : IsMultiTrigPoly (P + Q) := by
  classical
  obtain ⟨S₁, c₁, h₁⟩ := hP; obtain ⟨S₂, c₂, h₂⟩ := hQ
  refine ⟨S₁ ∪ S₂, fun k ↦ (if k ∈ S₁ then c₁ k else 0) + (if k ∈ S₂ then c₂ k else 0),
    fun x ↦ ?_⟩
  simp only [Pi.add_apply, h₁ x, h₂ x, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left (fun k _ hk ↦ by simp [hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  · rw [← Finset.sum_subset Finset.subset_union_right (fun k _ hk ↦ by simp [hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]

/-- Closure of `IsMultiTrigPoly` under negation. -/
theorem IsMultiTrigPoly.neg {d : ℕ} {P : PeriodicTorus d → ℂ} (hP : IsMultiTrigPoly P) :
    IsMultiTrigPoly (-P) := by
  obtain ⟨S, c, hc⟩ := hP
  exact ⟨S, fun k ↦ -c k, fun x ↦ by simp [hc x, neg_mul, Finset.sum_neg_distrib]⟩

/-- Closure of `IsMultiTrigPoly` under subtraction. -/
theorem IsMultiTrigPoly.sub {d : ℕ} {P Q : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) (hQ : IsMultiTrigPoly Q) : IsMultiTrigPoly (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

/-- Closure of `IsMultiTrigPoly` under complex scalar multiplication `c₀ • P`. -/
theorem IsMultiTrigPoly.const_smul {d : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) (c₀ : ℂ) : IsMultiTrigPoly (c₀ • P) := by
  obtain ⟨S, c, hc⟩ := hP
  exact ⟨S, fun k ↦ c₀ * c k, fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hc x, Finset.mul_sum, mul_assoc]⟩

/-- Every multidimensional trigonometric polynomial is continuous on `PeriodicTorus d`. -/
theorem IsMultiTrigPoly.continuous {d : ℕ} {P : PeriodicTorus d → ℂ} (hP : IsMultiTrigPoly P) :
    Continuous P := by
  obtain ⟨S, c, hc⟩ := hP; rw [funext hc]
  exact continuous_finset_sum_apply S _ fun k _ ↦ continuous_const.mul (continuous_multiFourier k)

/-- Every multidimensional trigonometric polynomial belongs to `L^p(𝕋^d)` for all `0 ≤ p ≤ ∞`. -/
theorem IsMultiTrigPoly.memLp {d : ℕ} {P : PeriodicTorus d → ℂ} (hP : IsMultiTrigPoly P)
    (p : ℝ≥0∞) : MemLp P p (periodicTorusHaar d) :=
  memLp_of_continuous_periodicTorus hP.continuous p

/-- Every multidimensional trigonometric polynomial is integrable on `PeriodicTorus d`. -/
theorem IsMultiTrigPoly.integrable {d : ℕ} {P : PeriodicTorus d → ℂ} (hP : IsMultiTrigPoly P) :
    Integrable P (periodicTorusHaar d) :=
  (hP.memLp 1).integrable le_rfl

/-- A function `f : PeriodicTorus d → ℂ` has **rectangular Fourier spectrum in `[-N, N]^d`** if
`f̂(k) = 0` whenever `|k_j| > N` for some coordinate `j`. -/
def HasRectSpectrumLe {d : ℕ} (N : ℕ) (f : PeriodicTorus d → ℂ) : Prop :=
  ∀ k : Fin d → ℤ, (∃ j : Fin d, (N : ℤ) < |k j|) → multiFourierCoeff f k = 0

/-- Definitional formula for `AddCircle.HasRectSpectrumLe`. -/
theorem hasRectSpectrumLe_def {d : ℕ} (N : ℕ) (f : PeriodicTorus d → ℂ) :
    HasRectSpectrumLe N f =
      ∀ k : Fin d → ℤ, (∃ j : Fin d, (N : ℤ) < |k j|) → multiFourierCoeff f k = 0 := by rfl

/-- Unfolding equivalence for `AddCircle.HasRectSpectrumLe`. -/
theorem hasRectSpectrumLe_iff {d : ℕ} {N : ℕ} {f : PeriodicTorus d → ℂ} :
    HasRectSpectrumLe N f ↔
      ∀ k : Fin d → ℤ, (∃ j : Fin d, (N : ℤ) < |k j|) → multiFourierCoeff f k = 0 := by rfl

private lemma hasRectSpectrumLe_iff_notMem_rectFreqBox {d : ℕ} {N : ℕ}
    {f : PeriodicTorus d → ℂ} :
    HasRectSpectrumLe N f ↔
      ∀ k : Fin d → ℤ, k ∉ rectFreqBox (fun _ ↦ N) → multiFourierCoeff f k = 0 := by
  simp only [hasRectSpectrumLe_iff, mem_rectFreqBox, not_forall, not_le]

/-- The zero function has rectangular spectrum bounded by `N` for all `N : ℕ`. -/
theorem hasRectSpectrumLe_zero {d : ℕ} (N : ℕ) :
    HasRectSpectrumLe N (0 : PeriodicTorus d → ℂ) :=
  fun k _ ↦ multiFourierCoeff_zero k

/-- Monotonicity of `HasRectSpectrumLe` in the spectral degree `N`. -/
theorem HasRectSpectrumLe.mono {d : ℕ} {M N : ℕ} (hMN : M ≤ N) {f : PeriodicTorus d → ℂ}
    (hf : HasRectSpectrumLe M f) : HasRectSpectrumLe N f :=
  fun k ⟨j, hj⟩ ↦ hf k ⟨j, lt_of_le_of_lt (Nat.cast_le.mpr hMN) hj⟩

/-- Closure of `HasRectSpectrumLe N` under addition of integrable functions. -/
theorem HasRectSpectrumLe.add {d : ℕ} {N : ℕ} {f g : PeriodicTorus d → ℂ}
    (hf_int : Integrable f (periodicTorusHaar d)) (hg_int : Integrable g (periodicTorusHaar d))
    (hf : HasRectSpectrumLe N f) (hg : HasRectSpectrumLe N g) :
    HasRectSpectrumLe N (f + g) := by
  intro k hk; rw [multiFourierCoeff_add hf_int hg_int, hf k hk, hg k hk, add_zero]

/-- Closure of `HasRectSpectrumLe N` under negation. -/
theorem HasRectSpectrumLe.neg {d : ℕ} {N : ℕ} {f : PeriodicTorus d → ℂ}
    (hf : HasRectSpectrumLe N f) : HasRectSpectrumLe N (-f) := by
  intro k hk; rw [multiFourierCoeff_neg, hf k hk, neg_zero]

/-- Closure of `HasRectSpectrumLe N` under subtraction of integrable functions. -/
theorem HasRectSpectrumLe.sub {d : ℕ} {N : ℕ} {f g : PeriodicTorus d → ℂ}
    (hf_int : Integrable f (periodicTorusHaar d)) (hg_int : Integrable g (periodicTorusHaar d))
    (hf : HasRectSpectrumLe N f) (hg : HasRectSpectrumLe N g) :
    HasRectSpectrumLe N (f - g) := by
  intro k hk; rw [multiFourierCoeff_sub hf_int hg_int, hf k hk, hg k hk, sub_zero]

/-- Closure of `HasRectSpectrumLe N` under scalar multiplication `c • f`. -/
theorem HasRectSpectrumLe.const_smul {d : ℕ} {N : ℕ} {f : PeriodicTorus d → ℂ}
    (hf : HasRectSpectrumLe N f) (c : ℂ) : HasRectSpectrumLe N (c • f) := by
  intro k hk; rw [multiFourierCoeff_const_smul, hf k hk, mul_zero]

private lemma multiFourierCoeff_of_eq_sum_multiFourier {d : ℕ} {P : PeriodicTorus d → ℂ}
    {S : Finset (Fin d → ℤ)} {c : (Fin d → ℤ) → ℂ}
    (hP : ∀ x : PeriodicTorus d, P x = ∑ m ∈ S, c m * multiFourier m x) (k : Fin d → ℤ) :
    multiFourierCoeff P k = if k ∈ S then c k else 0 := by
  rw [funext hP, multiFourierCoeff_finset_sum S (fun m x ↦ c m * multiFourier m x)
    (fun m _ ↦ ((continuous_multiFourier m).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) k]
  have hterm (m : Fin d → ℤ) :
      multiFourierCoeff (fun x ↦ c m * multiFourier m x) k =
        c m * (if m = k then 1 else 0) := by
    rw [show (fun x ↦ c m * multiFourier m x) = c m • multiFourier m from rfl,
      multiFourierCoeff_const_smul, multiFourierCoeff_multiFourier]
  simp_rw [hterm]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk]) (fun h ↦ absurd hk h)]
    simp [hk]
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ k from fun h ↦ hk (h ▸ hm)],
      ite_eq_right hk]

/-- Every `rectPartialSum n f` with `∀ j, n j ≤ N` has spectrum in `[-N, N]^d`. -/
theorem hasRectSpectrumLe_rectPartialSum {d : ℕ} {n : Fin d → ℕ} {N : ℕ}
    (hn : ∀ j : Fin d, n j ≤ N) (f : PeriodicTorus d → ℂ) :
    HasRectSpectrumLe N (rectPartialSum n f) := by
  intro k ⟨j, hj⟩
  have hk_not : k ∉ rectFreqBox n := by
    rw [mem_rectFreqBox]; push Not
    exact ⟨j, lt_of_le_of_lt (Nat.cast_le.mpr (hn j)) hj⟩
  rw [multiFourierCoeff_of_eq_sum_multiFourier (rectPartialSum_apply n f) k, ite_eq_right hk_not]

/-- **Finite Fourier expansion** of a trigonometric polynomial `P` with spectrum in `[-N, N]^d`. -/
theorem eq_sum_rectFreqBox_of_isMultiTrigPoly_of_hasRectSpectrumLe {d : ℕ} {N : ℕ}
    {P : PeriodicTorus d → ℂ} (hP : IsMultiTrigPoly P) (hspec : HasRectSpectrumLe N P)
    (x : PeriodicTorus d) :
    P x = ∑ k ∈ rectFreqBox (fun _ ↦ N), multiFourierCoeff P k * multiFourier k x := by
  classical
  obtain ⟨S, c, hc⟩ := hP
  have hcoeff := multiFourierCoeff_of_eq_sum_multiFourier hc
  have hS_eq : ∑ k ∈ S, c k * multiFourier k x =
      ∑ k ∈ S, multiFourierCoeff P k * multiFourier k x :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k, ite_eq_left hk]
  rw [hc x, hS_eq]
  have hspec' := hasRectSpectrumLe_iff_notMem_rectFreqBox.mp hspec
  have h1 : ∑ k ∈ S, multiFourierCoeff P k * multiFourier k x =
      ∑ k ∈ S ∪ rectFreqBox (fun _ ↦ N), multiFourierCoeff P k * multiFourier k x :=
    Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ by
      rw [hcoeff k, ite_eq_right hk, zero_mul]
  have h2 : ∑ k ∈ rectFreqBox (fun _ ↦ N), multiFourierCoeff P k * multiFourier k x =
      ∑ k ∈ S ∪ rectFreqBox (fun _ ↦ N), multiFourierCoeff P k * multiFourier k x :=
    Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by
      rw [hspec' k hk, zero_mul]
  exact h1.trans h2.symm

/-- **Rectangular partial-sum stability**: if `P` is a trigonometric polynomial with spectrum in
`[-N, N]^d` and `N ≤ n_j` for every coordinate `j`, then `S_n P = P`. -/
theorem rectPartialSum_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe {d : ℕ} {N : ℕ}
    {n : Fin d → ℕ} {P : PeriodicTorus d → ℂ} (hP : IsMultiTrigPoly P)
    (hspec : HasRectSpectrumLe N P) (hn : ∀ j : Fin d, N ≤ n j) (x : PeriodicTorus d) :
    rectPartialSum n P x = P x := by
  rw [rectPartialSum_apply, eq_sum_rectFreqBox_of_isMultiTrigPoly_of_hasRectSpectrumLe hP hspec x]
  have hspec' := hasRectSpectrumLe_iff_notMem_rectFreqBox.mp hspec
  exact (Finset.sum_subset (rectFreqBox_mono hn) fun k _ hk ↦ by
    rw [hspec' k hk, zero_mul]).symm

/-! ### 4. $L^p(\mathbb{T}^d)$ Norm and $L^p$ Modulus of Continuity -/

/-- Real-valued $L^p$ norm `‖f‖_{L^p(𝕋^d)} = (∫_{𝕋^d} ‖f(x)‖^p dm_d(x))^{1/p}` on
`PeriodicTorus d` for real exponent `p`. -/
def periodicLpNorm {d : ℕ} (p : ℝ) (f : PeriodicTorus d → ℂ) : ℝ :=
  (eLpNorm f (ENNReal.ofReal p) (periodicTorusHaar d)).toReal

/-- Definitional formula for `AddCircle.periodicLpNorm`. -/
theorem periodicLpNorm_def {d : ℕ} (p : ℝ) (f : PeriodicTorus d → ℂ) :
    periodicLpNorm p f = (eLpNorm f (ENNReal.ofReal p) (periodicTorusHaar d)).toReal := by rfl

/-- Nonnegativity of `periodicLpNorm p f`. -/
theorem periodicLpNorm_nonneg {d : ℕ} (p : ℝ) (f : PeriodicTorus d → ℂ) :
    0 ≤ periodicLpNorm p f := ENNReal.toReal_nonneg

@[simp, grind =]
theorem periodicLpNorm_zero {d : ℕ} (p : ℝ) :
    periodicLpNorm p (0 : PeriodicTorus d → ℂ) = 0 := by simp [periodicLpNorm]

/-- On `periodicTorusHaar d`, the $L^p$ norm (`0 < p`) of a constant `c` equals `‖c‖`. -/
theorem periodicLpNorm_const {d : ℕ} {p : ℝ} (hp : 0 < p) (c : ℂ) :
    periodicLpNorm p (fun _ : PeriodicTorus d ↦ c) = ‖c‖ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [periodicLpNorm_def, eLpNorm_const c hp0 (MeasureTheory.IsProbabilityMeasure.ne_zero _)]
  simp

@[simp, grind =]
theorem periodicLpNorm_neg {d : ℕ} (p : ℝ) (f : PeriodicTorus d → ℂ) :
    periodicLpNorm p (-f) = periodicLpNorm p f := by
  rw [periodicLpNorm_def, periodicLpNorm_def, eLpNorm_neg]

/-- Scalar homogeneity `‖c • f‖_p = ‖c‖ * ‖f‖_p` of `periodicLpNorm`. -/
theorem periodicLpNorm_const_smul {d : ℕ} (p : ℝ) (c : ℂ) (f : PeriodicTorus d → ℂ) :
    periodicLpNorm p (c • f) = ‖c‖ * periodicLpNorm p f := by
  rw [periodicLpNorm_def, periodicLpNorm_def, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Almost-everywhere congruence invariance of `periodicLpNorm`. -/
theorem periodicLpNorm_congr_ae {d : ℕ} (p : ℝ) {f g : PeriodicTorus d → ℂ}
    (hfg : f =ᵐ[periodicTorusHaar d] g) :
    periodicLpNorm p f = periodicLpNorm p g := by
  rw [periodicLpNorm_def, periodicLpNorm_def, eLpNorm_congr_ae hfg]

/-- **Minkowski triangle inequality** for `periodicLpNorm` when `1 ≤ p` and `f, g ∈ L^p(𝕋^d)`. -/
theorem periodicLpNorm_add_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {f g : PeriodicTorus d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    (hg : MemLp g (ENNReal.ofReal p) (periodicTorusHaar d)) :
    periodicLpNorm p (f + g) ≤ periodicLpNorm p f + periodicLpNorm p g := by
  have hle : eLpNorm (f + g) (ENNReal.ofReal p) (periodicTorusHaar d) ≤
      eLpNorm f (ENNReal.ofReal p) (periodicTorusHaar d) +
        eLpNorm g (ENNReal.ofReal p) (periodicTorusHaar d) :=
    eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)
  have hfin := ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩
  rw [periodicLpNorm_def, periodicLpNorm_def, periodicLpNorm_def,
    ← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono hfin hle

/-- Subtraction triangle inequality for `periodicLpNorm` when `1 ≤ p` and `f, g ∈ L^p(𝕋^d)`. -/
theorem periodicLpNorm_sub_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {f g : PeriodicTorus d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    (hg : MemLp g (ENNReal.ofReal p) (periodicTorusHaar d)) :
    periodicLpNorm p (f - g) ≤ periodicLpNorm p f + periodicLpNorm p g := by
  rw [sub_eq_add_neg, ← periodicLpNorm_neg p g]
  exact periodicLpNorm_add_le hp hf hg.neg

/-- Translation invariance `‖f(· + h)‖_p = ‖f‖_p` of `periodicLpNorm` on `PeriodicTorus d`. -/
theorem periodicLpNorm_comp_add_right {d : ℕ} (p : ℝ) (f : PeriodicTorus d → ℂ)
    (h : PeriodicTorus d) :
    periodicLpNorm p (fun x ↦ f (x + h)) = periodicLpNorm p f := by
  rw [periodicLpNorm_def, periodicLpNorm_def]
  have hemb : MeasurableEmbedding (· + h : PeriodicTorus d → PeriodicTorus d) :=
    measurableEmbedding_addRight h
  have hmap : Measure.map (· + h) (periodicTorusHaar d) = periodicTorusHaar d :=
    map_add_right_eq_self (periodicTorusHaar d) h
  conv_rhs => rw [← hmap, hemb.eLpNorm_map_measure]
  rfl

/-- On the probability space `periodicTorusHaar d`, `‖f‖_1 ≤ ‖f‖_p` when `1 ≤ p` and
`f ∈ L^p(𝕋^d)`. -/
theorem periodicLpNorm_one_le_periodicLpNorm {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d)) :
    periodicLpNorm 1 f ≤ periodicLpNorm p f := by
  rw [periodicLpNorm_def, periodicLpNorm_def, ENNReal.ofReal_one]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hp))

/-- Integral power identity `(periodicLpNorm p f)^p = ∫_{𝕋^d} ‖f(x)‖^p dm_d(x)` for `1 ≤ p` and
`f ∈ L^p(𝕋^d)`. -/
theorem periodicLpNorm_rpow_eq_integral_norm_rpow {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d)) :
    periodicLpNorm p f ^ p = ∫ x : PeriodicTorus d, ‖f x‖ ^ p ∂periodicTorusHaar d := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have heq := hf.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp_pos.le] at heq
  have hint_nonneg : 0 ≤ ∫ x : PeriodicTorus d, ‖f x‖ ^ p ∂periodicTorusHaar d :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [periodicLpNorm_def, heq, ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nonneg p⁻¹),
    ← Real.rpow_mul hint_nonneg, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

/-- Identification `periodicLpNorm 1 f = ∫_{𝕋^d} ‖f(x)‖ dm_d(x)` for integrable `f`. -/
theorem periodicLpNorm_one_eq_integral_norm {d : ℕ} {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) :
    periodicLpNorm 1 f = ∫ x : PeriodicTorus d, ‖f x‖ ∂periodicTorusHaar d := by
  simpa using periodicLpNorm_rpow_eq_integral_norm_rpow le_rfl
    (by simpa using memLp_one_iff_integrable.mpr hf)

/-- Identification `periodicLpNorm 2 f ^ 2 = ∫_{𝕋^d} ‖f(x)‖^2 dm_d(x)` for `f ∈ L^2(𝕋^d)`. -/
theorem periodicLpNorm_two_sq_eq_integral_norm_sq {d : ℕ} {f : PeriodicTorus d → ℂ}
    (hf : MemLp f 2 (periodicTorusHaar d)) :
    periodicLpNorm 2 f ^ 2 = ∫ x : PeriodicTorus d, ‖f x‖ ^ 2 ∂periodicTorusHaar d := by
  simpa [Real.rpow_two] using
    periodicLpNorm_rpow_eq_integral_norm_rpow (p := 2) one_le_two (by simpa using hf)

/-- **$L^p$ modulus of continuity**
`ω(δ, f)_p = sup_{‖h‖_{𝕋^d} ≤ max(0, δ)} ‖f(· + h) - f(·)‖_{L^p(𝕋^d)}` on `PeriodicTorus d`. -/
def periodicLpModulus {d : ℕ} (p δ : ℝ) (f : PeriodicTorus d → ℂ) : ℝ :=
  sSup ((fun h : PeriodicTorus d ↦ periodicLpNorm p (fun x ↦ f (x + h) - f x)) ''
    {h : PeriodicTorus d | ‖h‖ ≤ max 0 δ})

/-- Definitional `sSup` formula for `AddCircle.periodicLpModulus`. -/
theorem periodicLpModulus_def {d : ℕ} (p δ : ℝ) (f : PeriodicTorus d → ℂ) :
    periodicLpModulus p δ f =
      sSup ((fun h : PeriodicTorus d ↦ periodicLpNorm p (fun x ↦ f (x + h) - f x)) ''
        {h : PeriodicTorus d | ‖h‖ ≤ max 0 δ}) := by rfl

/-- Nonnegativity of `periodicLpModulus p δ f`. -/
theorem periodicLpModulus_nonneg {d : ℕ} (p δ : ℝ) (f : PeriodicTorus d → ℂ) :
    0 ≤ periodicLpModulus p δ f :=
  Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact periodicLpNorm_nonneg _ _

/-- For `δ ≤ 0`, `periodicLpModulus p δ f = 0`. -/
theorem periodicLpModulus_of_nonpos {d : ℕ} (p : ℝ) {δ : ℝ} (hδ : δ ≤ 0)
    (f : PeriodicTorus d → ℂ) : periodicLpModulus p δ f = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (periodicLpModulus_nonneg p δ f)
  rintro _ ⟨h, hh, rfl⟩
  change ‖h‖ ≤ max 0 δ at hh
  rw [max_eq_left hδ, norm_le_zero_iff] at hh
  subst hh
  simp only [add_zero, sub_self]
  exact (periodicLpNorm_zero p).le

@[simp, grind =]
theorem periodicLpModulus_zero_scale {d : ℕ} (p : ℝ) (f : PeriodicTorus d → ℂ) :
    periodicLpModulus p 0 f = 0 := periodicLpModulus_of_nonpos p le_rfl f

@[simp, grind =]
theorem periodicLpModulus_zero_fun {d : ℕ} (p δ : ℝ) :
    periodicLpModulus p δ (0 : PeriodicTorus d → ℂ) = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (periodicLpModulus_nonneg p δ _)
  rintro _ ⟨_, -, rfl⟩
  simp only [Pi.zero_apply, sub_zero]
  exact (periodicLpNorm_zero p).le

@[simp]
theorem periodicLpModulus_const {d : ℕ} (p δ : ℝ) (c : ℂ) :
    periodicLpModulus p δ (fun _ : PeriodicTorus d ↦ c) = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (periodicLpModulus_nonneg p δ _)
  rintro _ ⟨_, -, rfl⟩
  simp only [sub_self]
  exact (periodicLpNorm_zero p).le

private lemma memLp_comp_add_right_periodicTorus {d : ℕ} {q : ℝ≥0∞} {f : PeriodicTorus d → ℂ}
    (hf : MemLp f q (periodicTorusHaar d)) (h : PeriodicTorus d) :
    MemLp (fun x ↦ f (x + h)) q (periodicTorusHaar d) :=
  hf.comp_measurePreserving (measurePreserving_add_right (periodicTorusHaar d) h)

/-- The set of $L^p$ translation-increment norms over `{h | ‖h‖ ≤ r}` is bounded above by
`2 * periodicLpNorm p f` when `1 ≤ p` and `f ∈ L^p(𝕋^d)`. -/
theorem bddAbove_periodicLpModulus_image {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (r : ℝ)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d)) :
    BddAbove ((fun h : PeriodicTorus d ↦ periodicLpNorm p (fun x ↦ f (x + h) - f x)) ''
      {h : PeriodicTorus d | ‖h‖ ≤ r}) := by
  refine ⟨2 * periodicLpNorm p f, ?_⟩
  rintro _ ⟨h, -, rfl⟩
  have hle := MeasureTheory.eLpNorm_comp_add_sub_le_two_mul hf.aestronglyMeasurable
    (ENNReal.one_le_ofReal.mpr hp) h
  have hfin := ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hf.eLpNorm_lt_top.ne
  simpa [periodicLpNorm_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hle

/-- Pointwise shift bound `‖f(· + h) - f(·)‖_p ≤ periodicLpModulus p δ f` when `1 ≤ p`,
`f ∈ L^p(𝕋^d)`, `0 ≤ δ`, and `‖h‖ ≤ δ`. -/
theorem periodicLpNorm_add_sub_le_periodicLpModulus {d : ℕ} {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 ≤ δ)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    {h : PeriodicTorus d} (hh : ‖h‖ ≤ δ) :
    periodicLpNorm p (fun x ↦ f (x + h) - f x) ≤ periodicLpModulus p δ f := by
  rw [periodicLpModulus_def, max_eq_right hδ]
  exact le_csSup (bddAbove_periodicLpModulus_image hp δ hf) ⟨h, hh, rfl⟩

/-- Monotonicity of `δ ↦ periodicLpModulus p δ f` for `1 ≤ p` and `f ∈ L^p(𝕋^d)`. -/
theorem periodicLpModulus_mono {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : PeriodicTorus d → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d)) :
    Monotone fun δ ↦ periodicLpModulus p δ f :=
  fun _ δ₂ h₁₂ ↦ Real.sSup_le
    (by
      rintro _ ⟨h, hh, rfl⟩
      exact le_csSup (bddAbove_periodicLpModulus_image hp (max 0 δ₂) hf)
        ⟨h, hh.trans (max_le_max_left 0 h₁₂), rfl⟩)
    (periodicLpModulus_nonneg p δ₂ f)

/-- Subadditivity of `periodicLpModulus` in `f` for `1 ≤ p` and `f, g ∈ L^p(𝕋^d)`. -/
theorem periodicLpModulus_add_fun_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (δ : ℝ)
    {f g : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    (hg : MemLp g (ENNReal.ofReal p) (periodicTorusHaar d)) :
    periodicLpModulus p δ (f + g) ≤ periodicLpModulus p δ f + periodicLpModulus p δ g := by
  refine Real.sSup_le ?_
    (add_nonneg (periodicLpModulus_nonneg p δ f) (periodicLpModulus_nonneg p δ g))
  rintro _ ⟨h, hh, rfl⟩
  dsimp only
  have hsplit : (fun x ↦ (f + g) (x + h) - (f + g) x) =
      (fun x ↦ f (x + h) - f x) + (fun x ↦ g (x + h) - g x) := by
    ext x; simp only [Pi.add_apply]; abel
  rw [hsplit]
  exact (periodicLpNorm_add_le hp
    ((memLp_comp_add_right_periodicTorus hf h).sub hf)
    ((memLp_comp_add_right_periodicTorus hg h).sub hg)).trans
      (add_le_add (le_csSup (bddAbove_periodicLpModulus_image hp (max 0 δ) hf) ⟨h, hh, rfl⟩)
        (le_csSup (bddAbove_periodicLpModulus_image hp (max 0 δ) hg) ⟨h, hh, rfl⟩))

private lemma periodicLpNorm_nsmul_shift_sub_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    (v : PeriodicTorus d) :
    ∀ k : ℕ, periodicLpNorm p (fun x ↦ f (x + k • v) - f x) ≤
      (k : ℝ) * periodicLpNorm p (fun x ↦ f (x + v) - f x)
  | 0 => by
      simp only [zero_smul, add_zero, sub_self, Nat.cast_zero, zero_mul]
      exact (periodicLpNorm_zero p).le
  | k + 1 => by
      have hdecomp : (fun x ↦ f (x + (k + 1) • v) - f x) =
          (fun x ↦ f ((x + k • v) + v) - f (x + k • v)) + (fun x ↦ f (x + k • v) - f x) := by
        ext x; simp only [add_nsmul, one_nsmul, Pi.add_apply]; abel_nf
      have h1 : MemLp (fun x ↦ f ((x + k • v) + v) - f (x + k • v))
          (ENNReal.ofReal p) (periodicTorusHaar d) :=
        ((memLp_comp_add_right_periodicTorus hf v).sub hf).comp_measurePreserving
          (measurePreserving_add_right (periodicTorusHaar d) (k • v))
      have h2 : MemLp (fun x ↦ f (x + k • v) - f x) (ENNReal.ofReal p) (periodicTorusHaar d) :=
        (memLp_comp_add_right_periodicTorus hf (k • v)).sub hf
      calc
        periodicLpNorm p (fun x ↦ f (x + (k + 1) • v) - f x)
            ≤ periodicLpNorm p (fun x ↦ f ((x + k • v) + v) - f (x + k • v)) +
                periodicLpNorm p (fun x ↦ f (x + k • v) - f x) := by
              rw [hdecomp]; exact periodicLpNorm_add_le hp h1 h2
        _ = periodicLpNorm p (fun x ↦ f (x + v) - f x) +
              periodicLpNorm p (fun x ↦ f (x + k • v) - f x) := by
              rw [periodicLpNorm_comp_add_right p (fun z ↦ f (z + v) - f z) (k • v)]
        _ ≤ periodicLpNorm p (fun x ↦ f (x + v) - f x) +
              (k : ℝ) * periodicLpNorm p (fun x ↦ f (x + v) - f x) :=
              add_le_add le_rfl (periodicLpNorm_nsmul_shift_sub_le hp hf v k)
        _ = ((k + 1 : ℕ) : ℝ) * periodicLpNorm p (fun x ↦ f (x + v) - f x) := by push_cast; ring

/-- **Integer-scale subadditivity** `ω(m δ, f)_p ≤ m ω(δ, f)_p` of `periodicLpModulus` on
`PeriodicTorus d` for `1 ≤ p`, `f ∈ L^p(𝕋^d)`, `0 ≤ δ`, and `m : ℕ`. -/
theorem periodicLpModulus_nat_mul_le {d : ℕ} {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 ≤ δ)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d)) (m : ℕ) :
    periodicLpModulus p ((m : ℝ) * δ) f ≤ (m : ℝ) * periodicLpModulus p δ f := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [periodicLpModulus_def, max_eq_right (mul_nonneg hm_pos.le hδ)]
  refine Real.sSup_le ?_ (mul_nonneg hm_pos.le (periodicLpModulus_nonneg p δ f))
  rintro _ ⟨h, hh, rfl⟩
  change ‖h‖ ≤ (m : ℝ) * δ at hh
  let u : Fin d → ℝ := fun j ↦ (exists_real_lift_norm_addCircle_two_pi (h j)).choose
  have hu_spec (j : Fin d) :
      (u j : AddCircle (2 * Real.pi)) = h j ∧ |u j| = ‖h j‖ ∧ |u j| ≤ Real.pi :=
    (exists_real_lift_norm_addCircle_two_pi (h j)).choose_spec
  let v : PeriodicTorus d := fun j ↦ ((u j / (m : ℝ) : ℝ) : AddCircle (2 * Real.pi))
  have hmv : m • v = h := by
    ext j; dsimp only [v]
    rw [Pi.smul_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne',
      (hu_spec j).1]
  have hv_norm : ‖v‖ ≤ δ := by
    refine (pi_norm_le_iff_of_nonneg hδ).mpr fun j ↦ ?_
    dsimp only [v]
    have habs_half : |u j / (m : ℝ)| ≤ |2 * Real.pi| / 2 := by
      rw [abs_div, abs_of_pos hm_pos, abs_of_pos Real.two_pi_pos]
      calc
        |u j| / (m : ℝ) ≤ |u j| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hm_ge_one
        _ ≤ Real.pi := by simpa using (hu_spec j).2.2
        _ = 2 * Real.pi / 2 := by ring
    rw [(AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne').mpr habs_half,
      abs_div, abs_of_pos hm_pos, (hu_spec j).2.1, div_le_iff₀ hm_pos]
    linarith [(norm_coord_le_norm_periodicTorus h j).trans hh]
  calc
    periodicLpNorm p (fun x ↦ f (x + h) - f x)
        = periodicLpNorm p (fun x ↦ f (x + m • v) - f x) := by rw [hmv]
    _ ≤ (m : ℝ) * periodicLpNorm p (fun x ↦ f (x + v) - f x) :=
        periodicLpNorm_nsmul_shift_sub_le hp hf v m
    _ ≤ (m : ℝ) * periodicLpModulus p δ f :=
        mul_le_mul_of_nonneg_left
          (periodicLpNorm_add_sub_le_periodicLpModulus hp hδ hf hv_norm) hm_pos.le

/-- Vanishing `periodicLpModulus p δ f → 0` as `δ → 0` for `1 ≤ p` and `f ∈ L^p(𝕋^d)`. -/
theorem tendsto_periodicLpModulus_nhds_zero {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d)) :
    Tendsto (fun δ ↦ periodicLpModulus p δ f) (𝓝 0) (𝓝 0) := by
  have htr := hf.tendsto_eLpNorm_comp_add_sub (ENNReal.one_le_ofReal.mpr hp) ENNReal.ofReal_ne_top
  have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htr
  rw [ENNReal.toReal_zero] at htoReal
  rw [Metric.tendsto_nhds] at htoReal ⊢
  intro ε hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp (htoReal (ε / 2) (half_pos hε))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hr_pos)] with δ hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (periodicLpModulus_nonneg p δ f)]
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · rw [periodicLpModulus_of_nonpos p hδ0 f]; exact hε
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδ
    have hle : periodicLpModulus p δ f ≤ ε / 2 := by
      rw [periodicLpModulus_def, max_eq_right hδ0.le]
      refine Real.sSup_le ?_ (half_pos hε).le
      rintro _ ⟨h, hh, rfl⟩
      have hh_ball : h ∈ Metric.ball (0 : PeriodicTorus d) r := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hh (hδ.trans (half_lt_self hr_pos))
      have hdist := hr h hh_ball
      rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hdist
      exact hdist.le
    linarith

/-! ### 5. Iterated Logarithms and Pringsheim Convergence Filter -/

/-- First logarithm `Λ_1(δ) = log(1 / δ)`. -/
def iterLog1 (δ : ℝ) : ℝ := Real.log (1 / δ)

/-- Definitional formula for `AddCircle.iterLog1`. -/
theorem iterLog1_def (δ : ℝ) : iterLog1 δ = Real.log (1 / δ) := by rfl

/-- Second iterated logarithm `Λ_2(δ) = log(log(e^e / δ))`. -/
def iterLog2 (δ : ℝ) : ℝ := Real.log (Real.log (Real.exp (Real.exp 1) / δ))

/-- Definitional formula for `AddCircle.iterLog2`. -/
theorem iterLog2_def (δ : ℝ) :
    iterLog2 δ = Real.log (Real.log (Real.exp (Real.exp 1) / δ)) := by rfl

/-- Third iterated logarithm `Λ_3(δ) = log(log(log(e^{e^e} / δ)))`. -/
def iterLog3 (δ : ℝ) : ℝ := Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ)))

/-- Definitional formula for `AddCircle.iterLog3`. -/
theorem iterLog3_def (δ : ℝ) :
    iterLog3 δ = Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ))) := by rfl

/-- On `δ ∈ (0, 1/2]`, `log 2 ≤ iterLog1 δ`. -/
theorem log_two_le_iterLog1 {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Real.log 2 ≤ iterLog1 δ := by
  rw [iterLog1_def]
  exact Real.log_le_log zero_lt_two ((le_div_iff₀ hδ.1).mpr (by linarith [hδ.2]))

/-- On `δ ∈ (0, 1/2]`, `0 < iterLog1 δ`. -/
theorem iterLog1_pos {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    0 < iterLog1 δ := (Real.log_pos one_lt_two).trans_le (log_two_le_iterLog1 hδ)

/-- Algebraic simplification `iterLog2 δ = log(e + iterLog1 δ)` for `0 < δ`. -/
theorem iterLog2_eq_log_exp_one_add_iterLog1 {δ : ℝ} (hδ : 0 < δ) :
    iterLog2 δ = Real.log (Real.exp 1 + iterLog1 δ) := by
  rw [iterLog2_def, iterLog1_def, div_eq_mul_one_div,
    Real.log_mul (Real.exp_ne_zero _) (one_div_pos.mpr hδ).ne', Real.log_exp]

private lemma log_exp_exp_exp_div_eq {δ : ℝ} (hδ : 0 < δ) :
    Real.log (Real.exp (Real.exp (Real.exp 1)) / δ) = Real.exp (Real.exp 1) + iterLog1 δ := by
  rw [iterLog1_def, div_eq_mul_one_div,
    Real.log_mul (Real.exp_ne_zero _) (one_div_pos.mpr hδ).ne', Real.log_exp]

/-- On `δ ∈ (0, 1/2]`, `1 < iterLog2 δ`. -/
theorem one_lt_iterLog2 {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    1 < iterLog2 δ := by
  rw [iterLog2_eq_log_exp_one_add_iterLog1 hδ.1]
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (Real.exp 1 + iterLog1 δ) :=
        Real.log_lt_log (Real.exp_pos 1) (lt_add_of_pos_right _ (iterLog1_pos hδ))

/-- On `δ ∈ (0, 1/2]`, `1 < iterLog3 δ`. -/
theorem one_lt_iterLog3 {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    1 < iterLog3 δ := by
  rw [iterLog3_def, log_exp_exp_exp_div_eq hδ.1]
  have h1 : Real.exp 1 < Real.log (Real.exp (Real.exp 1) + iterLog1 δ) := by
    calc
      Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ < Real.log (Real.exp (Real.exp 1) + iterLog1 δ) :=
          Real.log_lt_log (Real.exp_pos _) (lt_add_of_pos_right _ (iterLog1_pos hδ))
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (Real.log (Real.exp (Real.exp 1) + iterLog1 δ)) :=
        Real.log_lt_log (Real.exp_pos 1) h1

/-- Lower comparison `(1 / 2) * log(e + Λ_2(δ)) ≤ Λ_3(δ)` for `δ ∈ (0, 1/2]`. -/
theorem half_mul_log_exp_one_add_iterLog2_le_iterLog3 {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (1 / 2 : ℝ) * Real.log (Real.exp 1 + iterLog2 δ) ≤ iterLog3 δ := by
  have ht : 0 < iterLog1 δ := iterLog1_pos hδ
  have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hee : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr (by linarith)
  set u : ℝ := Real.log (Real.exp (Real.exp 1) + iterLog1 δ)
  have hu_gt_e : Real.exp 1 < u := by
    calc
      Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ < u := Real.log_lt_log (Real.exp_pos _) (lt_add_of_pos_right _ ht)
  have hu_gt_two : 2 < u := h2e.trans hu_gt_e
  have h2_lt_u : iterLog2 δ < u := by
    rw [iterLog2_eq_log_exp_one_add_iterLog1 hδ.1]
    exact Real.log_lt_log (by positivity) (by linarith)
  have hsq : Real.exp 1 + iterLog2 δ ≤ u ^ 2 := by nlinarith
  have hlhs_pos : 0 < Real.exp 1 + iterLog2 δ :=
    add_pos (Real.exp_pos 1) (zero_lt_one.trans (one_lt_iterLog2 hδ))
  have hlog : Real.log (Real.exp 1 + iterLog2 δ) ≤ 2 * iterLog3 δ := by
    rw [iterLog3_def, log_exp_exp_exp_div_eq hδ.1]
    calc
      Real.log (Real.exp 1 + iterLog2 δ) ≤ Real.log (u ^ 2) := Real.log_le_log hlhs_pos hsq
      _ = 2 * Real.log u := by rw [Real.log_pow]; norm_num
  linarith

/-- Upper comparison `Λ_3(δ) ≤ log(e + Λ_2(δ))` for `δ ∈ (0, 1/2]`. -/
theorem iterLog3_le_log_exp_one_add_iterLog2 {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    iterLog3 δ ≤ Real.log (Real.exp 1 + iterLog2 δ) := by
  have ht : 0 < iterLog1 δ := iterLog1_pos hδ
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hee1 : 1 ≤ Real.exp (Real.exp 1) := Real.one_le_exp (Real.exp_nonneg 1)
  have hprod : Real.exp (Real.exp 1) + iterLog1 δ ≤
      Real.exp (Real.exp 1) * (Real.exp 1 + iterLog1 δ) := by
    nlinarith [Real.exp_pos (Real.exp 1)]
  have hu_le : Real.log (Real.exp (Real.exp 1) + iterLog1 δ) ≤ Real.exp 1 + iterLog2 δ := by
    rw [iterLog2_eq_log_exp_one_add_iterLog1 hδ.1]
    calc
      Real.log (Real.exp (Real.exp 1) + iterLog1 δ)
          ≤ Real.log (Real.exp (Real.exp 1) * (Real.exp 1 + iterLog1 δ)) :=
            Real.log_le_log (by positivity) hprod
      _ = Real.exp 1 + Real.log (Real.exp 1 + iterLog1 δ) := by
            rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
  have hu_pos : 0 < Real.log (Real.exp (Real.exp 1) + iterLog1 δ) := by
    calc
      (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      _ = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ < Real.log (Real.exp (Real.exp 1) + iterLog1 δ) :=
          Real.log_lt_log (Real.exp_pos _) (lt_add_of_pos_right _ ht)
  rw [iterLog3_def, log_exp_exp_exp_div_eq hδ.1]
  exact Real.log_le_log hu_pos hu_le

/-- Minimum coordinate `min_{1 ≤ j ≤ d} n_j` indexing Pringsheim rectangular convergence for
`1 ≤ d`. -/
def pringsheimMin {d : ℕ} (hd : 1 ≤ d) (n : Fin d → ℕ) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) n

/-- Definitional formula for `AddCircle.pringsheimMin`. -/
theorem pringsheimMin_def {d : ℕ} (hd : 1 ≤ d) (n : Fin d → ℕ) :
    pringsheimMin hd n = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) n := by rfl

/-- `pringsheimMin hd n ≤ n j` for every coordinate `j : Fin d`. -/
theorem pringsheimMin_le {d : ℕ} (hd : 1 ≤ d) (n : Fin d → ℕ) (j : Fin d) :
    pringsheimMin hd n ≤ n j := Finset.inf'_le n (Finset.mem_univ j)

/-- `M ≤ pringsheimMin hd n` holds if and only if `M ≤ n j` for all `j : Fin d`. -/
theorem le_pringsheimMin_iff {d : ℕ} {hd : 1 ≤ d} {M : ℕ} {n : Fin d → ℕ} :
    M ≤ pringsheimMin hd n ↔ ∀ j : Fin d, M ≤ n j := by
  simp [pringsheimMin_def, Finset.le_inf'_iff]

/-- On `Fin d → ℕ` (`1 ≤ d`), pulling back `Filter.atTop` along `min_{1 ≤ j ≤ d} n_j` coincides
with the product order filter `Filter.atTop`. -/
theorem comap_pringsheimMin_atTop_eq {d : ℕ} (hd : 1 ≤ d) :
    Filter.comap (pringsheimMin hd) Filter.atTop = (Filter.atTop : Filter (Fin d → ℕ)) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  refine le_antisymm ?_ ?_
  · intro s hs
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
    refine ⟨Set.Ici (Finset.univ.sup' hne N), Filter.Ici_mem_atTop _, fun n hn ↦ hN n fun j ↦ ?_⟩
    exact (Finset.le_sup' N (Finset.mem_univ j)).trans ((le_pringsheimMin_iff.mp hn) j)
  · intro s hs
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
    obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp ht
    exact Filter.mem_atTop_sets.mpr ⟨fun _ ↦ M, fun n hn ↦ hts (hM _ (le_pringsheimMin_iff.mpr hn))⟩

/-- **Pringsheim convergence characterization**: `F(n) → L` along `Filter.atTop` on `Fin d → ℕ`
(`1 ≤ d`) if and only if `F(n) → L` as `min_{1 ≤ j ≤ d} n_j → ∞`. -/
theorem tendsto_pringsheim_iff {d : ℕ} (hd : 1 ≤ d) (F : (Fin d → ℕ) → ℂ) (L : ℂ) :
    Tendsto F Filter.atTop (𝓝 L) ↔
      Tendsto F (Filter.comap (pringsheimMin hd) Filter.atTop) (𝓝 L) := by
  rw [comap_pringsheimMin_atTop_eq hd]

end Papers.arxiv_2606_12920
