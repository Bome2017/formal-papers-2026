module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Zayyani, Felipe A. P. de Figueiredo,
   "Fluid Antenna Multiple Access for Noise Modulation", arXiv:2608.30104 (v1),
   https://arxiv.org/abs/2608.30104v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2608_30104.Model
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms

/-!
# Bit-State-Aware Interference MGF for Two-Level NoiseMod-FAMA

This module formalizes the moment-generating function (MGF) derivations in Section IV of Zayyani
and de Figueiredo (`arXiv:2608.30104v1`): the noncentral
chi-squared law and exact single-port MGF $M_G(s)$ of the integer-$\mu$
$\kappa$-$\mu$ channel power gain at any port $k$ of the Jakes-correlated benchmark, and the
exact marginal MGF $M_J(s)$ of the random-bit aggregate interference
$J = \sum_{i=1}^{N_I} P_{i, B_i} G_i$ with heterogeneous user powers.

## Main declarations

* `kappaMuMGF`: exact single-port integer-$\mu$ $\kappa$-$\mu$ MGF
  $M_G(s) = (1 - vs)^{-\mu}\exp(\mu\kappa vs / (1 - vs))$ for $s < 1/v$.
* `hasLaw_kappaMuPort_noncentralChiSquared`, `hasLaw_kappaMuSinglePort_noncentralChiSquared`:
  scaled power $G_k / (v/2)$ follows $\chi'^2_{2\mu}(2\mu\kappa)$ at every port $k$ of the
  Jakes-correlated joint benchmark.
* `kappaMu_mgf_eq`: exact single-port MGF identity.
* `aggregateInterferenceMGF`, `aggregateInterference_mgf_domain`,
  `aggregateInterference_mgf_domain_nonpos`, `aggregateInterference_mgf_eq`: exact marginal MGF of
  random-bit aggregate interference $J = \sum_{i=1}^{N_I} P_{i,B_i} G_i$.

## Source correspondence

* `fama_noisemod_fama_journal.tex`:
  - `\label{eq:mgfG}`: `kappaMuMGF`, `kappaMu_mgf_eq`.
  - `\label{eq:mgfJ}`: `aggregateInterferenceMGF`, `aggregateInterference_mgf_domain`,
    `aggregateInterference_mgf_domain_nonpos`, `aggregateInterference_mgf_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2608_30104

/-! ### Single-port integer-μ κ-μ noncentral chi-squared law and MGF -/

/-- Exact single-port MGF of the integer-`μ` `κ`-`μ` channel power gain:
`M_G(s) = (1 - v * s) ^ (-μ) * exp (μ * κ * v * s / (1 - v * s))` for `s < 1 / v`. -/
def kappaMuMGF (κ : ℝ) (μ : ℕ) (v s : ℝ) : ℝ :=
  (1 - v * s) ^ (-(μ : ℝ)) * Real.exp ((μ : ℝ) * κ * v * s / (1 - v * s))

/-- Unfolding lemma for `kappaMuMGF`. -/
theorem kappaMuMGF_def (κ : ℝ) (μ : ℕ) (v s : ℝ) :
    kappaMuMGF κ μ v s =
      (1 - v * s) ^ (-(μ : ℝ)) * Real.exp ((μ : ℝ) * κ * v * s / (1 - v * s)) := by
  rfl

theorem kappaMuMGF_zero (κ : ℝ) (μ : ℕ) (v : ℝ) :
    kappaMuMGF κ μ v 0 = 1 := by
  rw [kappaMuMGF_def]
  simp

theorem kappaMuMGF_pos (κ : ℝ) (μ : ℕ) {v s : ℝ} (hvs : v * s < 1) :
    0 < kappaMuMGF κ μ v s := by
  rw [kappaMuMGF_def]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.2 hvs) _) (Real.exp_pos _)

private lemma properComplexGaussian_one_eq_map_pi_gaussianReal {v : ℝ} (hv : 0 < v) :
    TauCeti.Probability.properComplexGaussianMeasure 0
        ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))).map
        (fun x : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I) := by
  have hv2 : 0 < v / 2 := half_pos hv
  have h1 :
      (TauCeti.Probability.properComplexGaussianMeasure 0
          ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) =
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
          ((v / 2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))).map
          (TauCeti.complexToRealEuclidean (Fin 1)).symm := by
    rw [TauCeti.Probability.properComplexGaussianMeasure_def, map_zero]
    congr 2
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [TauCeti.Probability.complexGaussianRealCovariance_inl_inl]
      fin_cases i; fin_cases j; simp
    · rw [TauCeti.Probability.complexGaussianRealCovariance_inl_inr]
      fin_cases i; fin_cases j; simp
    · rw [TauCeti.Probability.complexGaussianRealCovariance_inr_inl]
      fin_cases i; fin_cases j; simp
    · rw [TauCeti.Probability.complexGaussianRealCovariance_inr_inr]
      fin_cases i; fin_cases j; simp
  have hf_meas : Measurable
      (fun x : Fin 2 → ℝ ↦
        WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ x 0) (fun _ : Fin 1 ↦ x 1))) := by
    refine (WithLp.measurable_toLp 2 _).comp ?_
    refine measurable_pi_iff.2 fun s ↦ ?_
    rcases s with s | s
    · simpa [Sum.elim] using measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) 0
    · simpa [Sum.elim] using measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) 1
  have hpi :
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
          ((v / 2) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))) =
        (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))).map
          (fun x : Fin 2 → ℝ ↦
            WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ x 0) (fun _ : Fin 1 ↦ x 1))) := by
    refine Measure.ext_of_charFun ?_
    ext u
    rw [ProbabilityTheory.charFun_multivariateGaussian (Matrix.PosSemidef.one.smul hv2.le)]
    have hmap :
        charFun ((Measure.pi fun _ : Fin 2 ↦
            ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))).map
          (fun x : Fin 2 → ℝ ↦
            WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ x 0) (fun _ : Fin 1 ↦ x 1)))) u =
        ∫ x : Fin 2 → ℝ,
          Complex.exp (Complex.I * (u (Sum.inl 0) * x 0 + u (Sum.inr 0) * x 1 : ℝ))
          ∂(Measure.pi fun _ : Fin 2 ↦
            ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))) := by
      rw [MeasureTheory.charFun_apply, integral_map hf_meas.aemeasurable (by fun_prop)]
      congr 1
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr]
      congr 1
      push_cast
      ring
    rw [hmap]
    have hind :
        ∫ x : Fin 2 → ℝ,
          Complex.exp (Complex.I * (u (Sum.inl 0) * x 0 + u (Sum.inr 0) * x 1 : ℝ))
          ∂(Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))) =
        (∫ x0 : ℝ, Complex.exp (Complex.I * (u (Sum.inl 0) * x0 : ℝ))
          ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))) *
        (∫ x1 : ℝ, Complex.exp (Complex.I * (u (Sum.inr 0) * x1 : ℝ))
          ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))) := by
      let g : Fin 2 → ℝ → ℂ := fun i y ↦
        Complex.exp (Complex.I * ((if i = 0 then u (Sum.inl 0) else u (Sum.inr 0)) * y : ℝ))
      have hprod :
          (fun x : Fin 2 → ℝ ↦
            Complex.exp (Complex.I * (u (Sum.inl 0) * x 0 + u (Sum.inr 0) * x 1 : ℝ))) =
          fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2, g i (x i) := by
        ext x
        rw [Fin.prod_univ_two]
        simp only [g, ↓reduceIte, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod, Fin.prod_univ_two]
      rfl
    rw [hind]
    have hcf0 :
        (∫ x0 : ℝ, Complex.exp (Complex.I * (u (Sum.inl 0) * x0 : ℝ))
          ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))) =
        charFun (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))) (u (Sum.inl 0)) := by
      rw [MeasureTheory.charFun_apply_real]
      congr 1
      ext x0
      simp [mul_comm]
    have hcf1 :
        (∫ x1 : ℝ, Complex.exp (Complex.I * (u (Sum.inr 0) * x1 : ℝ))
          ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))) =
        charFun (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))) (u (Sum.inr 0)) := by
      rw [MeasureTheory.charFun_apply_real]
      congr 1
      ext x1
      simp [mul_comm]
    rw [hcf0, hcf1, ProbabilityTheory.charFun_gaussianReal, ProbabilityTheory.charFun_gaussianReal]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
      Real.coe_toNNReal _ hv2.le, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ← Complex.exp_add]
    have hsmul_inl : ((v / 2) • u.ofLp) (Sum.inl 0) = (v / 2) * u (Sum.inl 0) := rfl
    have hsmul_inr : ((v / 2) • u.ofLp) (Sum.inr 0) = (v / 2) * u (Sum.inr 0) := rfl
    have hinl : u.ofLp (Sum.inl 0) = u (Sum.inl 0) := rfl
    have hinr : u.ofLp (Sum.inr 0) = u (Sum.inr 0) := rfl
    rw [hsmul_inl, hsmul_inr, hinl, hinr]
    congr 1
    push_cast
    ring
  rw [h1, hpi, Measure.map_map (by fun_prop) hf_meas]
  congr 2
  ext x i
  fin_cases i
  simp [TauCeti.complexToRealEuclidean_symm_apply]

private lemma posSemidef_smul_map_ofReal {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hsymm : R.IsSymm) (hR : R.PosSemidef) {v : ℝ} (hv : 0 ≤ v) :
    ((v : ℂ) • R.map Complex.ofReal).PosSemidef := by
  have hentry : ∀ i j : Fin n,
      ((v : ℂ) • R.map Complex.ofReal) i j = (v : ℂ) * (R i j : ℂ) := fun _ _ ↦ rfl
  refine ⟨?_, fun u ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hsymm.apply j i]
  · rw [Finsupp.sum_fintype u _ (fun _ ↦ by
      simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero])]
    have hinner : ∀ i : Fin n,
        u.sum (fun j x ↦ star (u i) * ((v : ℂ) • R.map Complex.ofReal) i j * x) =
          ∑ j : Fin n, star (u i) * ((v : ℂ) * (R i j : ℂ)) * u j := by
      intro i
      rw [Finsupp.sum_fintype u _ (fun _ ↦ mul_zero _)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hentry i j]
    simp_rw [hinner]
    have hre_quad :
        (∑ i : Fin n, ∑ j : Fin n, star (u i) * ((v : ℂ) * (R i j : ℂ)) * u j).re =
        v * ((∑ i : Fin n, ∑ j : Fin n, (u i).re * R i j * (u j).re) +
          (∑ i : Fin n, ∑ j : Fin n, (u i).im * R i j * (u j).im)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hquad_re : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i).re * R i j * (u j).re := by
      let x : Fin n →₀ ℝ := (Finsupp.equivFunOnFinite (α := Fin n) (M := ℝ)).symm fun i ↦ (u i).re
      have h := hR.2 x
      rw [Finsupp.sum_fintype x _ (fun _ ↦ by
        simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero])] at h
      have hx_inner : ∀ i : Fin n,
          x.sum (fun j y ↦ star (x i) * R i j * y) =
            ∑ j : Fin n, (u i).re * R i j * (u j).re := by
        intro i
        rw [Finsupp.sum_fintype x _ (fun _ ↦ mul_zero _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [x]
      simp_rw [hx_inner] at h
      exact h
    have hquad_im : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i).im * R i j * (u j).im := by
      let y : Fin n →₀ ℝ := (Finsupp.equivFunOnFinite (α := Fin n) (M := ℝ)).symm fun i ↦ (u i).im
      have h := hR.2 y
      rw [Finsupp.sum_fintype y _ (fun _ ↦ by
        simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero])] at h
      have hy_inner : ∀ i : Fin n,
          y.sum (fun j z ↦ star (y i) * R i j * z) =
            ∑ j : Fin n, (u i).im * R i j * (u j).im := by
        intro i
        rw [Finsupp.sum_fintype y _ (fun _ ↦ mul_zero _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y]
      simp_rw [hy_inner] at h
      exact h
    have hS_re : 0 ≤ (∑ i : Fin n, ∑ j : Fin n,
        star (u i) * ((v : ℂ) * (R i j : ℂ)) * u j).re := by
      rw [hre_quad]
      exact mul_nonneg hv (add_nonneg hquad_re hquad_im)
    have hS_im : (∑ i : Fin n, ∑ j : Fin n,
        star (u i) * ((v : ℂ) * (R i j : ℂ)) * u j).im = 0 := by
      simp_rw [Complex.im_sum]
      have hskew : ∑ i : Fin n, ∑ j : Fin n,
            (star (u i) * ((v : ℂ) * (R i j : ℂ)) * u j).im =
          -(∑ i : Fin n, ∑ j : Fin n,
            (star (u i) * ((v : ℂ) * (R i j : ℂ)) * u j).im) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hsymm.apply j i]
        ring
      linarith
    exact Complex.nonneg_iff.2 ⟨hS_re, hS_im.symm⟩

private lemma jakesComplexCovariance_posSemidef (Np : ℕ) {v : ℝ} (hv : 0 ≤ v) (W : ℝ) :
    ((v : ℂ) • (jakesCorrelationMatrix Np W).map Complex.ofReal).PosSemidef :=
  posSemidef_smul_map_ofReal (jakesCorrelationMatrix_symm Np W)
    (jakesCorrelationMatrix_posSemidef Np W) hv

/-- Marginal equivalence at any port `k : Fin Np`: projecting `kappaMuJointMeasure Np μ Ω κ W`
onto port `k` recovers the single-port `N_p = 1, W = 0` joint cluster measure. -/
theorem map_port_kappaMuJointMeasure {Np μ : ℕ} {Ω κ : ℝ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ)
    (hμ : 1 ≤ μ) (W : ℝ) (k : Fin Np) :
    (kappaMuJointMeasure Np μ Ω κ W).map
        (fun (Z : Fin μ → Fin Np → ℂ) (c : Fin μ) (_ : Fin 1) ↦ Z c k) =
      kappaMuJointMeasure 1 μ Ω κ 0 := by
  set v : ℝ := kappaMuScatterVar Ω κ μ
  have hv : 0 < v := kappaMuScatterVar_pos hΩ hκ hμ
  have hpsd := jakesComplexCovariance_posSemidef Np hv.le W
  have hR1 : jakesCorrelationMatrix 1 0 = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp
  have hsub : ((v : ℂ) • (jakesCorrelationMatrix Np W).map Complex.ofReal).submatrix
      (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ k) =
      (kappaMuScatterVar Ω κ μ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b
    fin_cases a; fin_cases b
    simp [v, Matrix.submatrix_apply, jakesCorrelationMatrix_diag]
  have hzero_comp : ((0 : Fin Np → ℂ) ∘ fun _ : Fin 1 ↦ k) = (0 : Fin 1 → ℂ) := rfl
  rw [kappaMuJointMeasure_def, kappaMuJointMeasure_def, hR1,
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
  have hm_proj : Measurable (fun (z : Fin Np → ℂ) (_ : Fin 1) ↦ z k) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply k
  have hpi := Measure.pi_map_pi
    (μ := fun _ : Fin μ ↦ TauCeti.Probability.properComplexGaussianMeasure 0
      ((v : ℂ) • (jakesCorrelationMatrix Np W).map Complex.ofReal))
    (f := fun (_ : Fin μ) (z : Fin Np → ℂ) (_ : Fin 1) ↦ z k)
    (fun _ ↦ hm_proj.aemeasurable)
  rw [hpi]
  congr 1
  funext c
  have hcomp := TauCeti.Probability.map_comp_properComplexGaussianMeasure
    (0 : Fin Np → ℂ) hpsd (fun _ : Fin 1 ↦ k)
  change Measure.map (fun z ↦ z ∘ fun _ : Fin 1 ↦ k) _ = _
  rw [hcomp, hzero_comp, hsub]

/-- Under the single-port integer-`μ` `κ`-`μ` construction (`N_p = 1`, `W = 0`) with `Ω > 0`,
`κ ≥ 0`, and `μ ≥ 1`, the scaled power `G / (v / 2)` follows the noncentral chi-squared
distribution with `2 * μ` degrees of freedom and noncentrality parameter `2 * μ * κ`. -/
theorem hasLaw_kappaMuSinglePort_noncentralChiSquared {Ω κ : ℝ} {μ : ℕ}
    (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ) :
    HasLaw
      (fun Z : Fin μ → Fin 1 → ℂ ↦
        kappaMuJointPower Ω κ μ Z 0 / (kappaMuScatterVar Ω κ μ / 2))
      (TauCeti.Probability.noncentralChiSquaredMeasure ((2 * μ : ℕ) : ℝ)
        (Real.toNNReal (2 * (μ : ℝ) * κ)))
      (kappaMuJointMeasure 1 μ Ω κ 0) := by
  set v : ℝ := kappaMuScatterVar Ω κ μ
  set d : ℝ := kappaMuDominantAmp Ω κ μ
  have hv : 0 < v := kappaMuScatterVar_pos hΩ hκ hμ
  have hv2 : 0 < v / 2 := half_pos hv
  have hσ : 0 < Real.sqrt (v / 2) := Real.sqrt_pos.2 hv2
  have hd_sq : d ^ 2 = v * κ := by
    dsimp [d]
    rw [kappaMuDominantAmp_def]
    exact Real.sq_sqrt (mul_nonneg hv.le hκ)
  have hmeas : Measurable (fun Z : Fin μ → Fin 1 → ℂ ↦
      kappaMuJointPower Ω κ μ Z 0 / (v / 2)) := by
    simp_rw [kappaMuJointPower_def]
    fun_prop
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hR1 : jakesCorrelationMatrix 1 0 = 1 := by
    ext k l
    fin_cases k; fin_cases l
    simp
  have hmeas_eq : kappaMuJointMeasure 1 μ Ω κ 0 =
      (Measure.pi fun _ : Fin μ × Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
        (fun w : Fin μ × Fin 2 → ℝ ↦ fun (c : Fin μ) (_ : Fin 1) ↦
          ((Real.sqrt (v / 2) * w (c, 0) : ℝ) : ℂ) +
            ((Real.sqrt (v / 2) * w (c, 1) : ℝ) : ℂ) * Complex.I) := by
    rw [kappaMuJointMeasure_def, hR1,
      Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
    have hcomp1 : ∀ _ : Fin μ,
        TauCeti.Probability.properComplexGaussianMeasure 0
          ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
          (fun y : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦
            ((Real.sqrt (v / 2) * y 0 : ℝ) : ℂ) +
              ((Real.sqrt (v / 2) * y 1 : ℝ) : ℂ) * Complex.I) := by
      intro _
      rw [properComplexGaussian_one_eq_map_pi_gaussianReal hv]
      have hscale :
          (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (v / 2))) =
          (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
            (fun (y : Fin 2 → ℝ) (j : Fin 2) ↦ Real.sqrt (v / 2) * y j) := by
        rw [Measure.pi_map_pi fun _ : Fin 2 ↦
          (measurable_const_mul (Real.sqrt (v / 2))).aemeasurable]
        congr 1
        funext j
        have hm := ProbabilityTheory.gaussianReal_map_const_mul
          (Real.sqrt (v / 2)) (μ := 0) (v := 1)
        rw [hm]
        congr 1
        · ring
        · ext
          simp only [NNReal.coe_mk, mul_one, Real.coe_toNNReal _ hv2.le]
          exact (Real.sq_sqrt hv2.le).symm
      rw [hscale, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    have hpi_eq :
        (Measure.pi fun c : Fin μ ↦
          TauCeti.Probability.properComplexGaussianMeasure 0
            ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) =
        Measure.pi fun _ : Fin μ ↦
          (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
            (fun y : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦
              ((Real.sqrt (v / 2) * y 0 : ℝ) : ℂ) +
                ((Real.sqrt (v / 2) * y 1 : ℝ) : ℂ) * Complex.I) := by
      congr 1
      funext c
      exact hcomp1 c
    change (Measure.pi fun c : Fin μ ↦
        TauCeti.Probability.properComplexGaussianMeasure 0
          ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) = _
    rw [hpi_eq]
    have hpi_map :
        (Measure.pi fun _ : Fin μ ↦
          (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
            (fun y : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦
              ((Real.sqrt (v / 2) * y 0 : ℝ) : ℂ) +
                ((Real.sqrt (v / 2) * y 1 : ℝ) : ℂ) * Complex.I)) =
        (Measure.pi fun _ : Fin μ ↦
          Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
            (fun (w : Fin μ → Fin 2 → ℝ) (c : Fin μ) (_ : Fin 1) ↦
              ((Real.sqrt (v / 2) * w c 0 : ℝ) : ℂ) +
                ((Real.sqrt (v / 2) * w c 1 : ℝ) : ℂ) * Complex.I) := by
      refine (Measure.pi_map_pi ?_).symm
      intro _
      have hm_y : Measurable (fun y : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦
          ((Real.sqrt (v / 2) * y 0 : ℝ) : ℂ) +
            ((Real.sqrt (v / 2) * y 1 : ℝ) : ℂ) * Complex.I) := by fun_prop
      exact hm_y.aemeasurable
    have hcurry := (TauCeti.measurePreserving_piCurry
      (fun (_ : Fin μ) (_ : Fin 2) ↦ ProbabilityTheory.gaussianReal 0 1)).map_eq
    have hsigma :
        (Measure.pi fun _ : (c : Fin μ) × Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1) =
          (Measure.pi fun _ : Fin μ × Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
            (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
              (Equiv.sigmaEquivProd (Fin μ) (Fin 2)).symm) := by
      exact (Measure.pi_map_piCongrLeft (Equiv.sigmaEquivProd (Fin μ) (Fin 2)).symm
        (fun _ : (c : Fin μ) × Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1)).symm
    rw [hpi_map, ← hcurry, hsigma,
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  rw [hmeas_eq, Measure.map_map hmeas (by fun_prop)]
  set m : Fin μ × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then d / Real.sqrt (v / 2) else 0
  have hnc := TauCeti.Probability.map_sum_sq_pi_gaussianReal_noncentral m
  have hcard : ((Fintype.card (Fin μ × Fin 2) : ℕ) : ℝ) = ((2 * μ : ℕ) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hnoncent : (∑ p : Fin μ × Fin 2, ‖m p‖₊ ^ 2) = Real.toNNReal (2 * (μ : ℝ) * κ) := by
    ext
    simp only [Fin.isValue, Nat.ofNat_nonneg, Real.sqrt_div', Fintype.sum_prod_type,
      Fin.sum_univ_two, ↓reduceIte, nnNorm_div, div_pow, one_ne_zero, nnNorm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_pow, coe_nnNorm, norm_eq_abs, sq_abs, hd_sq, Real.sq_sqrt,
      Real.coe_toNNReal', m]
    rw [Real.sq_sqrt hv.le, max_eq_left (by positivity)]
    field_simp [hv.ne']
  rw [← hcard, ← hnoncent, ← hnc]
  have hshift_law :
      (Measure.pi fun i : Fin μ × Fin 2 ↦ ProbabilityTheory.gaussianReal (m i) 1) =
        (Measure.pi fun _ : Fin μ × Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
          (fun (w : Fin μ × Fin 2 → ℝ) (i : Fin μ × Fin 2) ↦ w i + m i) := by
    have hpi_shift :
        (Measure.pi fun _ : Fin μ × Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1).map
          (fun (w : Fin μ × Fin 2 → ℝ) (i : Fin μ × Fin 2) ↦ w i + m i) =
        Measure.pi fun i : Fin μ × Fin 2 ↦
          (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ x + m i) :=
      Measure.pi_map_pi fun i : Fin μ × Fin 2 ↦ (measurable_id.add_const (m i)).aemeasurable
    rw [hpi_shift]
    congr 1
    funext i
    have hadd := ProbabilityTheory.gaussianReal_map_add_const (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (m i)
    rw [zero_add] at hadd
    exact hadd.symm
  rw [hshift_law, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext w
  simp only [Function.comp_apply, kappaMuJointPower_def, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Complex.normSq_apply]
  have hre : (((d : ℂ) + (((Real.sqrt (v / 2) * w (c, 0) : ℝ) : ℂ) +
      ((Real.sqrt (v / 2) * w (c, 1) : ℝ) : ℂ) * Complex.I))).re =
      d + Real.sqrt (v / 2) * w (c, 0) := by
    simp
  have him : (((d : ℂ) + (((Real.sqrt (v / 2) * w (c, 0) : ℝ) : ℂ) +
      ((Real.sqrt (v / 2) * w (c, 1) : ℝ) : ℂ) * Complex.I))).im =
      Real.sqrt (v / 2) * w (c, 1) := by
    simp
  rw [hre, him]
  have hterm0 : (d + Real.sqrt (v / 2) * w (c, 0)) ^ 2 / (v / 2) =
      (w (c, 0) + d / Real.sqrt (v / 2)) ^ 2 := by
    have hsplit : d + Real.sqrt (v / 2) * w (c, 0) =
        Real.sqrt (v / 2) * (w (c, 0) + d / Real.sqrt (v / 2)) := by
      field_simp [hσ.ne']
      ring
    rw [hsplit, mul_pow, Real.sq_sqrt hv2.le]
    field_simp [hv2.ne']
  have hterm1 : (Real.sqrt (v / 2) * w (c, 1)) ^ 2 / (v / 2) = w (c, 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hv2.le]
    field_simp [hv2.ne']
  simp only [← sq]
  rw [add_div, hterm0, hterm1]
  simp [m]

/-- Marginal noncentral chi-squared law at an arbitrary port `k : Fin Np` of the Jakes-correlated
integer-`μ` `κ`-`μ` benchmark. -/
theorem hasLaw_kappaMuPort_noncentralChiSquared {Np μ : ℕ} {Ω κ : ℝ}
    (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ) (W : ℝ) (k : Fin Np) :
    HasLaw
      (fun Z : Fin μ → Fin Np → ℂ ↦
        kappaMuJointPower Ω κ μ Z k / (kappaMuScatterVar Ω κ μ / 2))
      (TauCeti.Probability.noncentralChiSquaredMeasure ((2 * μ : ℕ) : ℝ)
        (Real.toNNReal (2 * (μ : ℝ) * κ)))
      (kappaMuJointMeasure Np μ Ω κ W) := by
  have h1 := hasLaw_kappaMuSinglePort_noncentralChiSquared hΩ hκ hμ
  have hproj :
      (fun Z : Fin μ → Fin Np → ℂ ↦
        kappaMuJointPower Ω κ μ Z k / (kappaMuScatterVar Ω κ μ / 2)) =
      (fun Z' : Fin μ → Fin 1 → ℂ ↦
        kappaMuJointPower Ω κ μ Z' 0 / (kappaMuScatterVar Ω κ μ / 2)) ∘
        (fun (Z : Fin μ → Fin Np → ℂ) (c : Fin μ) (_ : Fin 1) ↦ Z c k) := by
    ext Z
    simp [kappaMuJointPower_def]
  rw [hproj]
  have hmeas_proj : Measurable
      (fun (Z : Fin μ → Fin Np → ℂ) (c : Fin μ) (_ : Fin 1) ↦ Z c k) := by fun_prop
  have h2 : HasLaw
      (fun (Z : Fin μ → Fin Np → ℂ) (c : Fin μ) (_ : Fin 1) ↦ Z c k)
      (kappaMuJointMeasure 1 μ Ω κ 0)
      (kappaMuJointMeasure Np μ Ω κ W) :=
    ⟨hmeas_proj.aemeasurable, map_port_kappaMuJointMeasure hΩ hκ hμ W k⟩
  exact h1.comp h2

/-- Exact single-port MGF identity `M_G(s) = (1 - v * s) ^ (-μ) * exp (μ * κ * v * s / (1 - v * s))`
for `s < 1 / v` (`v * s < 1`). -/
theorem kappaMu_mgf_eq {Ω κ : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    {s : ℝ} (hs : kappaMuScatterVar Ω κ μ * s < 1) :
    ProbabilityTheory.mgf
        (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0)
        (kappaMuJointMeasure 1 μ Ω κ 0) s =
      kappaMuMGF κ μ (kappaMuScatterVar Ω κ μ) s := by
  set v : ℝ := kappaMuScatterVar Ω κ μ
  have hv : 0 < v := kappaMuScatterVar_pos hΩ hκ hμ
  have hv2 : 0 < v / 2 := half_pos hv
  have hlaw := hasLaw_kappaMuSinglePort_noncentralChiSquared hΩ hκ hμ
  have hscaled : (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0) =
      fun Z ↦ (v / 2) * (kappaMuJointPower Ω κ μ Z 0 / (v / 2)) := by
    ext Z
    field_simp [hv2.ne']
  have hmgf_eq :
      ProbabilityTheory.mgf
        (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0 / (v / 2))
        (kappaMuJointMeasure 1 μ Ω κ 0) ((v / 2) * s) =
      ProbabilityTheory.mgf id
        (TauCeti.Probability.noncentralChiSquaredMeasure ((2 * μ : ℕ) : ℝ)
          (Real.toNNReal (2 * (μ : ℝ) * κ))) ((v / 2) * s) := by
    rw [ProbabilityTheory.mgf, ProbabilityTheory.mgf, ← hlaw.map_eq,
      integral_map hlaw.aemeasurable (by fun_prop)]
    rfl
  rw [hscaled, ProbabilityTheory.mgf_const_mul, hmgf_eq]
  have ht : (v / 2) * s < 2⁻¹ := by linarith
  have hk_nonneg : (0 : ℝ) ≤ ((2 * μ : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [TauCeti.Probability.mgf_id_noncentralChiSquaredMeasure hk_nonneg _ ht, kappaMuMGF_def]
  have hdeg : -(((2 * μ : ℕ) : ℝ) / 2) = -(μ : ℝ) := by
    push_cast
    ring
  have h1 : 1 - 2 * ((v / 2) * s) = 1 - v * s := by ring
  have h2 :
      ((Real.toNNReal (2 * (μ : ℝ) * κ) : ℝ) * ((v / 2) * s)) / (1 - v * s) =
        (μ : ℝ) * κ * v * s / (1 - v * s) := by
    rw [Real.coe_toNNReal _ (by positivity)]
    congr 1
    ring
  rw [hdeg, h1, h2]

/-! ### Exact marginal MGF of random-bit aggregate interference -/

/-- Exact marginal MGF of the random-bit aggregate interference `J = ∑_{i ∈ Iset} P_{i,B_i} G_i`
under independent equiprobable two-level NoiseMod interferers:
`M_J(s) = ∏_{i ∈ Iset} (M_G(P_{i,0} * s) + M_G(P_{i,1} * s)) / 2`. -/
def aggregateInterferenceMGF {ι : Type*} (P : ι → Bool → ℝ) (κ : ℝ) (μ : ℕ)
    (v s : ℝ) (Iset : Finset ι) : ℝ :=
  ∏ i ∈ Iset, (kappaMuMGF κ μ v (P i false * s) + kappaMuMGF κ μ v (P i true * s)) / 2

/-- Unfolding lemma for `aggregateInterferenceMGF`. -/
theorem aggregateInterferenceMGF_def {ι : Type*} (P : ι → Bool → ℝ) (κ : ℝ) (μ : ℕ)
    (v s : ℝ) (Iset : Finset ι) :
    aggregateInterferenceMGF P κ μ v s Iset =
      ∏ i ∈ Iset, (kappaMuMGF κ μ v (P i false * s) + kappaMuMGF κ μ v (P i true * s)) / 2 := by
  rfl

/-- Domain sufficiency: if `0 ≤ P i false ≤ P i true`, `0 < v`, and `v * P i true * s < 1`
for all `i ∈ Iset`, then `v * (P i b * s) < 1` holds for all `i ∈ Iset` and `b : Bool`. -/
theorem aggregateInterference_mgf_domain {ι : Type*} {P : ι → Bool → ℝ} {v s : ℝ}
    {Iset : Finset ι} (hv : 0 < v)
    (hP0 : ∀ i ∈ Iset, 0 ≤ P i false) (hP01 : ∀ i ∈ Iset, P i false ≤ P i true)
    (hs : ∀ i ∈ Iset, v * P i true * s < 1) :
    ∀ i ∈ Iset, ∀ b : Bool, v * (P i b * s) < 1 := by
  intro i hi b
  cases b
  · rcases le_or_gt 0 s with hs0 | hs0
    · calc
        v * (P i false * s) = (v * P i false) * s := by ring
        _ ≤ (v * P i true) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP01 i hi) hv.le) hs0
        _ = v * P i true * s := by ring
        _ < 1 := hs i hi
    · have hle : v * (P i false * s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hv.le (mul_nonpos_of_nonneg_of_nonpos (hP0 i hi) hs0.le)
      linarith
  · linarith [hs i hi]

/-- Laplace-transform domain sufficiency: for any `s ≤ 0` and nonnegative powers `0 ≤ P i b`
with `0 ≤ v`, the MGF domain condition `v * (P i b * s) < 1` holds automatically. -/
theorem aggregateInterference_mgf_domain_nonpos {ι : Type*} {P : ι → Bool → ℝ} {v s : ℝ}
    {Iset : Finset ι} (hv : 0 ≤ v) (hP : ∀ i ∈ Iset, ∀ b : Bool, 0 ≤ P i b) (hs : s ≤ 0) :
    ∀ i ∈ Iset, ∀ b : Bool, v * (P i b * s) < 1 := by
  intro i hi b
  have hle : v * (P i b * s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hv (mul_nonpos_of_nonneg_of_nonpos (hP i hi b) hs)
  linarith

private lemma integrable_exp_mul_kappaMuSinglePort {Ω κ : ℝ} {μ : ℕ}
    (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ) {t : ℝ} (ht : kappaMuScatterVar Ω κ μ * t < 1) :
    Integrable
      (fun Z : Fin μ → Fin 1 → ℂ ↦ Real.exp (t * kappaMuJointPower Ω κ μ Z 0))
      (kappaMuJointMeasure 1 μ Ω κ 0) := by
  set v : ℝ := kappaMuScatterVar Ω κ μ
  have hv : 0 < v := kappaMuScatterVar_pos hΩ hκ hμ
  have hlaw := hasLaw_kappaMuSinglePort_noncentralChiSquared hΩ hκ hμ
  have hint_nc : Integrable (fun x : ℝ ↦ Real.exp (((v / 2) * t) * x))
      (TauCeti.Probability.noncentralChiSquaredMeasure ((2 * μ : ℕ) : ℝ)
        (Real.toNNReal (2 * (μ : ℝ) * κ))) :=
    TauCeti.Probability.integrable_exp_mul_noncentralChiSquaredMeasure _ (by linarith)
  have hcomp := hlaw.integrable_fun_comp hint_nc
  convert hcomp using 1
  ext Z
  congr 1
  have hv_eq : kappaMuScatterVar Ω κ μ = v := rfl
  change t * kappaMuJointPower Ω κ μ Z 0 =
    (v / 2 * t) * (kappaMuJointPower Ω κ μ Z 0 / (kappaMuScatterVar Ω κ μ / 2))
  rw [hv_eq]
  field_simp [hv.ne']

private lemma singleInterferer_mgf_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {Prob : Measure Ω₀}
    [IsProbabilityMeasure Prob]
    {P : Bool → ℝ} {B : Ω₀ → Bool} {G : Ω₀ → ℝ}
    {Ω κ : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    (hB_meas : Measurable B) (_hG_meas : Measurable G)
    (hB_half : Prob {ω | B ω = false} = ENNReal.ofReal (1 / 2) ∧
      Prob {ω | B ω = true} = ENNReal.ofReal (1 / 2))
    (hBG_indep : ProbabilityTheory.IndepFun B G Prob)
    (hG_law : HasLaw G
      ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) Prob)
    {s : ℝ} (hs : ∀ b : Bool, kappaMuScatterVar Ω κ μ * (P b * s) < 1) :
    ProbabilityTheory.mgf (fun ω ↦ P (B ω) * G ω) Prob s =
      (kappaMuMGF κ μ (kappaMuScatterVar Ω κ μ) (P false * s) +
        kappaMuMGF κ μ (kappaMuScatterVar Ω κ μ) (P true * s)) / 2 := by
  have hG_pow_meas : Measurable (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0) := by
    simp_rw [kappaMuJointPower_def]
    fun_prop
  have hint_b : ∀ b : Bool, Integrable (fun ω ↦ Real.exp ((P b * s) * G ω)) Prob := by
    intro b
    have h1 := integrable_exp_mul_kappaMuSinglePort hΩ hκ hμ (hs b)
    have h2 : Integrable (fun x : ℝ ↦ Real.exp ((P b * s) * x))
        ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) :=
      (integrable_map_measure (by fun_prop) hG_pow_meas.aemeasurable).2 h1
    exact hG_law.integrable_fun_comp h2
  have hmgf_b : ∀ b : Bool,
      ∫ ω, Real.exp ((P b * s) * G ω) ∂Prob =
        kappaMuMGF κ μ (kappaMuScatterVar Ω κ μ) (P b * s) := by
    intro b
    rw [← integral_map hG_law.aemeasurable
          (by fun_prop : Continuous fun x : ℝ ↦ Real.exp ((P b * s) * x)).aestronglyMeasurable,
      hG_law.map_eq, integral_map hG_pow_meas.aemeasurable (by fun_prop)]
    exact kappaMu_mgf_eq hΩ hκ hμ (hs b)
  let indB : Bool → Bool → ℝ := fun b x ↦ if x = b then 1 else 0
  have hindB_meas : ∀ b : Bool, Measurable (indB b) := fun _ ↦ Measurable.of_discrete
  have hint_indB : ∀ b : Bool, Integrable (fun ω ↦ indB b (B ω)) Prob := fun b ↦
    Integrable.of_bound ((hindB_meas b).comp hB_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by dsimp [indB]; split_ifs <;> norm_num)
  have hint_indB_val : ∀ b : Bool, ∫ ω, indB b (B ω) ∂Prob = 1 / 2 := by
    intro b
    have heq : (fun ω ↦ indB b (B ω)) = (B ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [indB, Set.indicator]
    rw [heq, integral_indicator (hB_meas (measurableSet_singleton b)), setIntegral_const,
      smul_eq_mul, mul_one, Measure.real]
    cases b
    · change (Prob {ω | B ω = false}).toReal = 1 / 2
      rw [hB_half.1, ENNReal.toReal_ofReal (by norm_num)]
    · change (Prob {ω | B ω = true}).toReal = 1 / 2
      rw [hB_half.2, ENNReal.toReal_ofReal (by norm_num)]
  have hsplit : (fun ω ↦ Real.exp (s * (P (B ω) * G ω))) =
      fun ω ↦ indB false (B ω) * Real.exp ((P false * s) * G ω) +
        indB true (B ω) * Real.exp ((P true * s) * G ω) := by
    ext ω
    cases B ω <;> simp [indB, mul_left_comm, mul_comm]
  have hprod_int : ∀ b : Bool,
      Integrable (fun ω ↦ indB b (B ω) * Real.exp ((P b * s) * G ω)) Prob := by
    intro b
    exact (hBG_indep.comp (hindB_meas b) (by fun_prop : Measurable fun x : ℝ ↦
      Real.exp ((P b * s) * x))).integrable_mul (hint_indB b) (hint_b b)
  rw [ProbabilityTheory.mgf, hsplit, integral_add (hprod_int false) (hprod_int true)]
  have hmul_int : ∀ b : Bool,
      ∫ ω, indB b (B ω) * Real.exp ((P b * s) * G ω) ∂Prob =
        (∫ ω, indB b (B ω) ∂Prob) * (∫ ω, Real.exp ((P b * s) * G ω) ∂Prob) := by
    intro b
    exact (hBG_indep.comp (hindB_meas b) (by fun_prop : Measurable fun x : ℝ ↦
      Real.exp ((P b * s) * x))).integral_mul_eq_mul_integral
      (hint_indB b).aestronglyMeasurable (hint_b b).aestronglyMeasurable
  rw [hmul_int false, hmul_int true, hint_indB_val false, hint_indB_val true,
    hmgf_b false, hmgf_b true]
  ring

/-- Exact marginal MGF of the random-bit aggregate interference `J = ∑_{i ∈ Iset} P_{i,B_i} G_i`
under independent equiprobable two-level NoiseMod interferers with independent integer-`μ`
`κ`-`μ` single-port channel gains. -/
theorem aggregateInterference_mgf_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {Prob : Measure Ω₀}
    [IsProbabilityMeasure Prob] {ι : Type*}
    {P : ι → Bool → ℝ} {B : ι → Ω₀ → Bool} {G : ι → Ω₀ → ℝ}
    {Ω κ : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    (Iset : Finset ι)
    (hB_meas : ∀ i, Measurable (B i))
    (hG_meas : ∀ i, Measurable (G i))
    (hB_half : ∀ i ∈ Iset, Prob {ω | B i ω = false} = ENNReal.ofReal (1 / 2) ∧
      Prob {ω | B i ω = true} = ENNReal.ofReal (1 / 2))
    (hBG_indep : ∀ i ∈ Iset, ProbabilityTheory.IndepFun (B i) (G i) Prob)
    (hG_law : ∀ i ∈ Iset, HasLaw (G i)
      ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) Prob)
    (h_indep : ProbabilityTheory.iIndepFun
      (fun i (ω : Ω₀) ↦ P i (B i ω) * G i ω) Prob)
    {s : ℝ} (hs : ∀ i ∈ Iset, ∀ b : Bool, kappaMuScatterVar Ω κ μ * (P i b * s) < 1) :
    ProbabilityTheory.mgf
        (fun ω ↦ aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) Iset) Prob s =
      aggregateInterferenceMGF P κ μ (kappaMuScatterVar Ω κ μ) s Iset := by
  have hsum_fn :
      (fun ω ↦ aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) Iset) =
        ∑ i ∈ Iset, (fun ω ↦ P i (B i ω) * G i ω) := by
    ext ω
    simp [aggregateInterference_def]
  rw [hsum_fn,
    h_indep.mgf_sum (fun i ↦ (Measurable.of_discrete.comp (hB_meas i)).mul (hG_meas i)) Iset,
    aggregateInterferenceMGF_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact singleInterferer_mgf_eq hΩ hκ hμ (hB_meas i) (hG_meas i) (hB_half i hi)
    (hBG_indep i hi) (hG_law i hi) (hs i hi)

end Papers.arxiv_2608_30104

end
