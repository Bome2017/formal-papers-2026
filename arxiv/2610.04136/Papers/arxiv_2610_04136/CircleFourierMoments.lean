module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Circle Fourier Moment Characterization of Weighted Spherical Designs

Formalization of the unit-circle Fourier moment characterization of weighted spherical $k$-designs
from Section 5.1
of `arXiv:2610.04136v1` (*Continuous Families of Central Configurations for Even-Power Homogeneous
Potentials* by Paweł Nurowski):

* `circleAngleConfig`, `norm_circleAngleConfig`: unit-circle planar configuration
  $z_j = e^{i\theta_j} \in S^1 \subset \mathbb{C}$.
* `isWeightedSphericalDesign_circleAngleConfig_iff`: for positive masses $m_j > 0$
  ($M = \sum_j m_j > 0$), $z_j = e^{i\theta_j}$ forms a weighted spherical $k$-design on
  $S^1 \subset \mathbb{C}$ if and only if $\sum_{j=0}^{N-1} m_j e^{i\ell\theta_j} = 0$ for every
  $1 \le \ell \le k$.

## Main declarations

* `Papers.arxiv_2610_04136.circleAngleConfig`,
  `Papers.arxiv_2610_04136.norm_circleAngleConfig`,
  `Papers.arxiv_2610_04136.isWeightedSphericalDesign_circleAngleConfig_iff`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{subsec:circle-fourier-rank}`,
  `\label{eq:circle-fourier-spherical-average}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric MvPolynomial Set Finset TauCeti TauCeti.Probability
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology

local instance instFactTwoPiPosCircleFourier : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Circle Fourier moment characterization -/

section CircleFourierDesign

/-- Unit-circle planar configuration $z_j = e^{i\theta_j} \in S^1 \subset \mathbb{C}$
parameterized by real angles $\theta : \mathrm{Fin}\, N \to \mathbb{R}$. -/
@[expose] def circleAngleConfig {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) : ℂ :=
  Complex.exp ((θ j : ℂ) * Complex.I)

@[grind =]
theorem circleAngleConfig_apply {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    circleAngleConfig θ j = Complex.exp ((θ j : ℂ) * Complex.I) := rfl

/-- Every vertex of `circleAngleConfig θ` lies on the unit circle $S^1 \subset \mathbb{C}$. -/
@[simp, grind =]
theorem norm_circleAngleConfig {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    ‖circleAngleConfig θ j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (θ j)

private def chebyshevRePoly : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => 1
  | l + 1 => MvPolynomial.X 0 * chebyshevRePoly l - MvPolynomial.X 1 * chebyshevImPoly l
where
  chebyshevImPoly : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => 0
  | l + 1 => MvPolynomial.X 0 * chebyshevImPoly l + MvPolynomial.X 1 * chebyshevRePoly l

private lemma totalDegree_chebyshevPoly_le (l : ℕ) :
    (chebyshevRePoly l).totalDegree ≤ l ∧ (chebyshevRePoly.chebyshevImPoly l).totalDegree ≤ l := by
  induction l with
  | zero => simp [chebyshevRePoly, chebyshevRePoly.chebyshevImPoly]
  | succ m ih =>
    have hmul (i : Fin 2) {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ m) :
        (MvPolynomial.X (R := ℝ) i * p).totalDegree ≤ m + 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp only [MvPolynomial.totalDegree_X]; omega)
    refine ⟨?_, (MvPolynomial.totalDegree_add _ _).trans (max_le (hmul 0 ih.2) (hmul 1 ih.1))⟩
    rw [chebyshevRePoly, sub_eq_add_neg,
      show -(MvPolynomial.X 1 * chebyshevRePoly.chebyshevImPoly m) =
        MvPolynomial.C (-1 : ℝ) * (MvPolynomial.X 1 * chebyshevRePoly.chebyshevImPoly m) by simp]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hmul 0 ih.1)
      ((MvPolynomial.totalDegree_mul _ _).trans
        (by simp only [MvPolynomial.totalDegree_C, zero_add]; exact hmul 1 ih.2)))

private lemma eval_chebyshevPoly (l : ℕ) (z : ℂ) :
    MvPolynomial.eval (![z.re, z.im]) (chebyshevRePoly l) = (z ^ l).re ∧
      MvPolynomial.eval (![z.re, z.im]) (chebyshevRePoly.chebyshevImPoly l) = (z ^ l).im := by
  induction l with
  | zero => simp [chebyshevRePoly, chebyshevRePoly.chebyshevImPoly]
  | succ m ih =>
    simp only [chebyshevRePoly, chebyshevRePoly.chebyshevImPoly, map_sub, map_add, map_mul,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, ih.1, ih.2, pow_succ',
      Complex.mul_re, Complex.mul_im]
    exact ⟨trivial, trivial⟩

private lemma integral_uniformSphereMeasure_complex_zpow_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ m).re ∂(uniformSphereMeasure ℂ) = 0 ∧
      ∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ m).im ∂(uniformSphereMeasure ℂ) = 0 := by
  let h : AddCircle (2 * Real.pi) ≃ₜ Circle := AddCircle.homeomorphCircle'
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have h2m : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; ring
  have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [zpow_mul, zpow_ofNat, neg_one_sq, one_zpow]
  have hmap (g : ℂ → ℝ) :
      (∫ u : sphere (0 : ℂ) 1, g u ∂(uniformSphereMeasure ℂ)) =
        ∫ u : Circle, g u ∂(Measure.map h AddCircle.haarAddCircle) := by
    rw [TauCeti.Probability.map_homeomorphCircle'_haarAddCircle]; rfl
  constructor
  · rw [hmap (fun z : ℂ ↦ (z ^ m).re), h.measurableEmbedding.integral_map,
      AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
    have hpt (θ : ℝ) : (((h (θ : AddCircle (2 * Real.pi)) : Circle) : ℂ) ^ m).re =
        Real.cos ((m : ℝ) * θ) := by
      change (Complex.exp (θ * Complex.I) ^ m).re = _
      rw [← Complex.exp_int_mul,
        show (m : ℂ) * ((θ : ℂ) * Complex.I) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re]
    simp_rw [hpt, intervalIntegral.integral_comp_mul_left Real.cos hm_ne, mul_zero, integral_cos,
      h2m, Real.sin_int_mul_pi, Real.sin_zero, sub_self, smul_zero, mul_zero]
  · rw [hmap (fun z : ℂ ↦ (z ^ m).im), h.measurableEmbedding.integral_map,
      AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
    have hpt (θ : ℝ) : (((h (θ : AddCircle (2 * Real.pi)) : Circle) : ℂ) ^ m).im =
        Real.sin ((m : ℝ) * θ) := by
      change (Complex.exp (θ * Complex.I) ^ m).im = _
      rw [← Complex.exp_int_mul,
        show (m : ℂ) * ((θ : ℂ) * Complex.I) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I_im]
    simp_rw [hpt, intervalIntegral.integral_comp_mul_left Real.sin hm_ne, mul_zero, integral_sin,
      Real.cos_zero, h2m, Real.cos_int_mul_pi, h1, sub_self, smul_zero, mul_zero]

private lemma linearMap_complex_real_laurent (L : ℂ →ₗ[ℝ] ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ((L z : ℝ) : ℂ) =
      (((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2) * z ^ (1 : ℤ) +
        (((L 1 : ℂ) + Complex.I * (L Complex.I : ℂ)) / 2) * z ^ (-1 : ℤ) := by
  have hz_decomp : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hLz : L z = z.re * L 1 + z.im * L Complex.I := by
    have h1 : (z.re : ℂ) = z.re • (1 : ℂ) := by simp
    conv_lhs => rw [hz_decomp, h1, show (z.im : ℂ) * Complex.I = z.im • Complex.I from rfl,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hmul : z * star z = 1 := by rw [Complex.star_def, Complex.mul_conj', hz]; simp
  rw [zpow_one, zpow_neg_one, ← eq_inv_of_mul_eq_one_right hmul, hLz]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma prod_linearMap_complex_laurent :
    ∀ (d : ℕ) (f : Fin d → (ℂ →ₗ[ℝ] ℝ)),
      ∃ c : ℤ → ℂ, ∀ z : ℂ, ‖z‖ = 1 →
        ∏ a : Fin d, ((f a z : ℝ) : ℂ) = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), c m * z ^ m
  | 0, _ => ⟨fun m ↦ if m = 0 then 1 else 0, fun _ _ ↦ by simp⟩
  | d + 1, f => by
    obtain ⟨c₀, hc₀⟩ := prod_linearMap_complex_laurent d (fun a ↦ f a.castSucc)
    let α : ℂ := ((f (Fin.last d) 1 : ℂ) - Complex.I * (f (Fin.last d) Complex.I : ℂ)) / 2
    let β : ℂ := ((f (Fin.last d) 1 : ℂ) + Complex.I * (f (Fin.last d) Complex.I : ℂ)) / 2
    let I₀ : Finset ℤ := Finset.Icc (-(d : ℤ)) (d : ℤ)
    let I₁ : Finset ℤ := Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ)
    refine ⟨fun m ↦ (if m - 1 ∈ I₀ then α * c₀ (m - 1) else 0) +
        (if m + 1 ∈ I₀ then β * c₀ (m + 1) else 0), fun z hz1 ↦ ?_⟩
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
    rw [Fin.prod_univ_castSucc, hc₀ z hz1, linearMap_complex_real_laurent (f (Fin.last d)) hz1,
      mul_add, Finset.sum_mul, Finset.sum_mul]
    have hsub1 : Finset.image (fun m : ℤ ↦ m + 1) I₀ ⊆ I₁ := by
      intro x hx; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_Icc] at hm ⊢; omega
    have hsub2 : Finset.image (fun m : ℤ ↦ m - 1) I₀ ⊆ I₁ := by
      intro x hx; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_Icc] at hm ⊢; omega
    have hsum1 : (∑ m ∈ I₀, c₀ m * z ^ m * (α * z ^ (1 : ℤ))) =
        ∑ m ∈ I₁, (if m - 1 ∈ I₀ then α * c₀ (m - 1) else 0) * z ^ m := by
      rw [← Finset.sum_subset hsub1 (fun x _ hx ↦ by
            have : x - 1 ∉ I₀ := fun h ↦ hx (Finset.mem_image.mpr ⟨x - 1, h, sub_add_cancel x 1⟩)
            simp [this]), Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : (m + 1) - 1 ∈ I₀ := by simpa using hm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), add_sub_cancel_right, zpow_add₀ hz_ne]; ring
    have hsum2 : (∑ m ∈ I₀, c₀ m * z ^ m * (β * z ^ (-1 : ℤ))) =
        ∑ m ∈ I₁, (if m + 1 ∈ I₀ then β * c₀ (m + 1) else 0) * z ^ m := by
      rw [← Finset.sum_subset hsub2 (fun x _ hx ↦ by
            have : x + 1 ∉ I₀ := fun h ↦
              hx (Finset.mem_image.mpr ⟨x + 1, h, add_sub_cancel_right x 1⟩)
            simp [this]), Finset.sum_image (fun _ _ _ _ h ↦ sub_left_inj.mp h)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : (m - 1) + 1 ∈ I₀ := by simpa using hm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), sub_add_cancel, zpow_neg_one,
        zpow_sub₀ hz_ne, zpow_one, div_eq_mul_inv]; ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma continuous_mvPolynomial_eval_circleFourier {r : ℕ} (P : MvPolynomial (Fin r) ℝ) :
    Continuous fun x : Fin r → ℝ ↦ MvPolynomial.eval x P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => convert hp.add hq using 1; ext x; simp
  | mul_X p i hp => convert hp.mul (continuous_apply i) using 1; ext x; simp

private lemma integral_finset_sum_circleFourier {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ from this.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs_i, hs_e⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_i := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_i.add hs_i, by rw [integral_add ha_i hs_i, hs_e]⟩

/-- Circle Fourier moment characterization: for positive
masses $m_j > 0$ ($M = \sum_j m_j > 0$), the unit-circle configuration $z_j = e^{i\theta_j}$ is a
weighted spherical $k$-design on $S^1 \subset \mathbb{C}$ if and only if
$\sum_{j=0}^{N-1} m_j e^{i\ell\theta_j} = 0$ for every $\ell \in \{1, \dots, k\}$. -/
theorem isWeightedSphericalDesign_circleAngleConfig_iff {N k : ℕ}
    {m : Fin N → ℝ} (hM : 0 < totalMass m) (hm : ∀ j : Fin N, 0 < m j) (θ : Fin N → ℝ) :
    IsWeightedSphericalDesign 1 k m (circleAngleConfig θ) ↔
      ∀ l ∈ Finset.Icc 1 k,
        ∑ j : Fin N, (m j : ℂ) * Complex.exp ((l : ℂ) * (θ j : ℂ) * Complex.I) = 0 := by
  rw [isWeightedSphericalDesign_iff]
  constructor
  · rintro ⟨_, _, _, _, hquad⟩ l hl
    rw [Finset.mem_Icc] at hl
    let L : Fin 2 → (ℂ →ₗ[ℝ] ℝ) := ![Complex.reLm, Complex.imLm]
    have hL (z : ℂ) : (fun a ↦ L a z) = ![z.re, z.im] := by funext a; fin_cases a <;> rfl
    have hexp_pow (j : Fin N) :
        Complex.exp ((l : ℂ) * (θ j : ℂ) * Complex.I) = (circleAngleConfig θ j) ^ l := by
      rw [circleAngleConfig_apply, ← Complex.exp_nat_mul]; congr 1; ring
    have hre_zero : ∑ j : Fin N, m j * ((circleAngleConfig θ j) ^ l).re = 0 := by
      have hq := hquad 2 L (chebyshevRePoly l) ((totalDegree_chebyshevPoly_le l).1.trans hl.2)
      simp_rw [hL, one_smul, (eval_chebyshevPoly l _).1] at hq
      have hint := (integral_uniformSphereMeasure_complex_zpow_eq_zero (m := (l : ℤ)) (by omega)).1
      rw [show (∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ l).re ∂(uniformSphereMeasure ℂ)) =
        ∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ (l : ℤ)).re ∂(uniformSphereMeasure ℂ) from rfl,
        hint, mul_eq_zero, inv_eq_zero] at hq
      exact hq.resolve_left hM.ne'
    have him_zero : ∑ j : Fin N, m j * ((circleAngleConfig θ j) ^ l).im = 0 := by
      have hq := hquad 2 L (chebyshevRePoly.chebyshevImPoly l)
        ((totalDegree_chebyshevPoly_le l).2.trans hl.2)
      simp_rw [hL, one_smul, (eval_chebyshevPoly l _).2] at hq
      have hint := (integral_uniformSphereMeasure_complex_zpow_eq_zero (m := (l : ℤ)) (by omega)).2
      rw [show (∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ l).im ∂(uniformSphereMeasure ℂ)) =
        ∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ (l : ℤ)).im ∂(uniformSphereMeasure ℂ) from rfl,
        hint, mul_eq_zero, inv_eq_zero] at hq
      exact hq.resolve_left hM.ne'
    simp_rw [hexp_pow]; apply Complex.ext
    · simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re]; exact hre_zero
    · simp only [Complex.im_sum, Complex.im_ofReal_mul, Complex.zero_im]; exact him_zero
  · intro hfourier
    refine ⟨zero_lt_one, hM, hm, norm_circleAngleConfig θ, ?_⟩
    have hfin : IsFiniteMeasure (uniformSphereMeasure ℂ) :=
      ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
    have hzpow_eq (z : ℤ) (hz_lo : -(k : ℤ) ≤ z) (hz_hi : z ≤ (k : ℤ)) :
        ((totalMass m : ℂ)⁻¹ * ∑ j : Fin N, (m j : ℂ) * (circleAngleConfig θ j) ^ z) =
          ((∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ z).re ∂(uniformSphereMeasure ℂ) : ℝ) : ℂ) +
            Complex.I *
              ((∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ z).im ∂(uniformSphereMeasure ℂ) : ℝ) : ℂ) := by
      have hM_ne : (totalMass m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
      rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
      · obtain ⟨l, rfl⟩ : ∃ l : ℕ, z = -(l : ℤ) := ⟨z.natAbs, by omega⟩
        have hl_mem : l ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsum_neg : ∑ j : Fin N, (m j : ℂ) * (circleAngleConfig θ j) ^ (-(l : ℤ)) = 0 := by
          have hconj : ∑ j : Fin N, (m j : ℂ) * (circleAngleConfig θ j) ^ (-(l : ℤ)) =
              star (∑ j : Fin N, (m j : ℂ) * Complex.exp ((l : ℂ) * (θ j : ℂ) * Complex.I)) := by
            rw [star_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h1 : Complex.exp ((l : ℂ) * (θ j : ℂ) * Complex.I) =
                (circleAngleConfig θ j) ^ (l : ℤ) := by
              rw [zpow_natCast, circleAngleConfig_apply, ← Complex.exp_nat_mul]; congr 1; ring
            have hmul : (circleAngleConfig θ j) ^ (l : ℤ) *
                star ((circleAngleConfig θ j) ^ (l : ℤ)) = 1 := by
              rw [Complex.star_def, Complex.mul_conj', norm_zpow, norm_circleAngleConfig,
                one_zpow]; simp
            rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, h1,
              zpow_neg, eq_inv_of_mul_eq_one_right hmul, mul_comm]
          rw [hconj, hfourier l hl_mem, star_zero]
        rw [hsum_neg, mul_zero,
          (integral_uniformSphereMeasure_complex_zpow_eq_zero (m := -(l : ℤ)) (by omega)).1,
          (integral_uniformSphereMeasure_complex_zpow_eq_zero (m := -(l : ℤ)) (by omega)).2]; simp
      · simp only [zpow_zero, mul_one, integral_const, smul_eq_mul, Complex.one_re, Complex.one_im,
          Complex.ofReal_zero, mul_zero, add_zero]
        rw [Measure.real, measure_univ, ENNReal.toReal_one, Complex.ofReal_one,
          ← Complex.ofReal_sum, ← totalMass_def]
        exact inv_mul_cancel₀ hM_ne
      · obtain ⟨l, rfl⟩ : ∃ l : ℕ, z = (l : ℤ) := ⟨z.natAbs, by omega⟩
        have hl_mem : l ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hexp_pow (j : Fin N) : (circleAngleConfig θ j) ^ (l : ℤ) =
            Complex.exp ((l : ℂ) * (θ j : ℂ) * Complex.I) := by
          rw [zpow_natCast, circleAngleConfig_apply, ← Complex.exp_nat_mul]; congr 1; ring
        simp_rw [hexp_pow]; rw [hfourier l hl_mem, mul_zero,
          (integral_uniformSphereMeasure_complex_zpow_eq_zero (m := (l : ℤ)) (by omega)).1,
          (integral_uniformSphereMeasure_complex_zpow_eq_zero (m := (l : ℤ)) (by omega)).2]; simp
    intro r L P hP
    have hmonom (s : Fin r →₀ ℕ) (hs : s ∈ P.support) :
        (totalMass m)⁻¹ * ∑ j : Fin N, m j * ∏ i ∈ s.support, (L i (circleAngleConfig θ j)) ^ s i =
          ∫ u : sphere (0 : ℂ) 1,
            ∏ i ∈ s.support, (L i ((1 : ℝ) • (u : ℂ))) ^ s i ∂(uniformSphereMeasure ℂ) := by
      let d : ℕ := s.sum (fun _ e ↦ e)
      have hdeg : d ≤ k := (MvPolynomial.le_totalDegree hs).trans hP
      let eS : s.support ≃ Fin (Fintype.card s.support) := Fintype.equivFin s.support
      let sz : Fin (Fintype.card s.support) → ℕ := fun a ↦ s (eS.symm a)
      have hsum_sz : ∑ a : Fin (Fintype.card s.support), sz a = d := by
        dsimp only [d, sz, Finsupp.sum]
        rw [Equiv.sum_comp eS.symm (fun i : s.support ↦ s i.1),
          Finset.sum_coe_sort s.support (fun a ↦ s a)]
      let eFin : Fin d ≃ (Σ i : s.support, Fin (s i)) :=
        (finCongr hsum_sz.symm).trans
          ((finBlockEquiv sz).symm.trans
            (Equiv.sigmaCongrLeft (β := fun i : s.support ↦ Fin (s i)) eS.symm))
      have hprod_eq (z : ℂ) :
          ((∏ i ∈ s.support, (L i z) ^ s i : ℝ) : ℂ) =
            ∏ a : Fin d, ((L (eFin a).1.1 z : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod, ← Finset.prod_coe_sort,
          show (∏ i : s.support, ((L i.1 z ^ s i.1 : ℝ) : ℂ)) =
              ∏ i : s.support, ∏ _b : Fin (s i.1), ((L i.1 z : ℝ) : ℂ) from
            Finset.prod_congr rfl fun i _ ↦ by
              rw [Complex.ofReal_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin],
          ← Fintype.prod_sigma (fun p : (Σ i : s.support, Fin (s i.1)) ↦ ((L p.1.1 z : ℝ) : ℂ)),
          ← Equiv.prod_comp eFin]
      obtain ⟨c, hc⟩ := prod_linearMap_complex_laurent d (fun a ↦ L (eFin a).1.1)
      let I_d : Finset ℤ := Finset.Icc (-(d : ℤ)) (d : ℤ)
      have hLHS_node (j : Fin N) : ∏ i ∈ s.support, (L i (circleAngleConfig θ j)) ^ s i =
          ∑ z ∈ I_d, (c z * (circleAngleConfig θ j) ^ z).re := by
        have hre := congrArg Complex.re (hprod_eq (circleAngleConfig θ j))
        rw [Complex.ofReal_re, hc _ (norm_circleAngleConfig θ j), Complex.re_sum] at hre; exact hre
      have hRHS_node (u : sphere (0 : ℂ) 1) : ∏ i ∈ s.support, (L i ((1 : ℝ) • (u : ℂ))) ^ s i =
          ∑ z ∈ I_d, (c z * (u : ℂ) ^ z).re := by
        rw [one_smul]; have hre := congrArg Complex.re (hprod_eq (u : ℂ))
        rw [Complex.ofReal_re, hc (u : ℂ) (mem_sphere_zero_iff_norm.mp u.2), Complex.re_sum] at hre
        exact hre
      have hcont_zpow (z : ℤ) : Continuous fun u : sphere (0 : ℂ) 1 ↦ (u : ℂ) ^ z :=
        continuous_subtype_val.zpow₀ z fun u ↦ Or.inl fun h0 ↦ by
          have hu := mem_sphere_zero_iff_norm.mp u.2; rw [h0] at hu; simp at hu
      simp_rw [hLHS_node, hRHS_node, Finset.mul_sum]
      rw [Finset.sum_comm, integral_finset_sum_circleFourier I_d
        (fun z (u : sphere (0 : ℂ) 1) ↦ (c z * (u : ℂ) ^ z).re) fun z _ ↦
          ((Complex.continuous_re.comp
            (continuous_const.mul (hcont_zpow z))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [Finset.mem_Icc] at hz
      have hre := congrArg (fun w : ℂ ↦ (c z * w).re) (hzpow_eq z (by omega) (by omega))
      have hlhs_z : (c z * ((totalMass m : ℂ)⁻¹ *
          ∑ j : Fin N, (m j : ℂ) * (circleAngleConfig θ j) ^ z)).re =
          (totalMass m)⁻¹ * ∑ j : Fin N, m j * (c z * (circleAngleConfig θ j) ^ z).re := by
        rw [← mul_assoc, mul_comm (c z), mul_assoc, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
          Finset.mul_sum, Complex.re_sum]
        refine congrArg ((totalMass m)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [← mul_assoc, mul_comm (c z), mul_assoc, Complex.re_ofReal_mul]
      have hrhs_z :
          (c z * (((∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ z).re ∂(uniformSphereMeasure ℂ) : ℝ) : ℂ) +
            Complex.I *
              ((∫ u : sphere (0 : ℂ) 1, ((u : ℂ) ^ z).im ∂(uniformSphereMeasure ℂ) : ℝ) : ℂ))).re =
            ∫ u : sphere (0 : ℂ) 1, (c z * (u : ℂ) ^ z).re ∂(uniformSphereMeasure ℂ) := by
        have hi1 : Integrable (fun u : sphere (0 : ℂ) 1 ↦ (c z).re * ((u : ℂ) ^ z).re)
            (uniformSphereMeasure ℂ) :=
          (continuous_const.mul (Complex.continuous_re.comp
            (hcont_zpow z))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun u : sphere (0 : ℂ) 1 ↦ (c z).im * ((u : ℂ) ^ z).im)
            (uniformSphereMeasure ℂ) :=
          (continuous_const.mul (Complex.continuous_im.comp
            (hcont_zpow z))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simp_rw [Complex.mul_re]
        rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul]; simp
      rw [← Finset.mul_sum, ← hlhs_z, ← hrhs_z, hre]
    simp_rw [one_smul, MvPolynomial.eval_eq', Finset.mul_sum]
    rw [Finset.sum_comm, integral_finset_sum_circleFourier P.support
      (fun s (u : sphere (0 : ℂ) 1) ↦ P.coeff s * ∏ i : Fin r, (L i (u : ℂ)) ^ s i)
      fun s _ ↦ by
        have hcont : Continuous fun u : sphere (0 : ℂ) 1 ↦
            MvPolynomial.eval (fun i ↦ L i (u : ℂ)) (MvPolynomial.monomial s (P.coeff s)) :=
          (continuous_mvPolynomial_eval_circleFourier _).comp (continuous_pi fun i ↦
            (L i).continuous_of_finiteDimensional.comp continuous_subtype_val)
        exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
          (Filter.Eventually.of_forall fun u ↦ by simp [MvPolynomial.eval_monomial])]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsupp_prod (w : Fin r → ℝ) : (∏ i : Fin r, w i ^ s i) = ∏ i ∈ s.support, w i ^ s i :=
      (Finsupp.prod_of_support_subset s (Finset.subset_univ _)
        (fun i e ↦ w i ^ e) (fun _ _ ↦ pow_zero _)).symm
    simp_rw [hsupp_prod]
    rw [← Finset.mul_sum, show (totalMass m)⁻¹ *
          ∑ j : Fin N, m j * (P.coeff s * ∏ i ∈ s.support, (L i (circleAngleConfig θ j)) ^ s i) =
          P.coeff s * ((totalMass m)⁻¹ *
            ∑ j : Fin N, m j * ∏ i ∈ s.support, (L i (circleAngleConfig θ j)) ^ s i) by
        simp_rw [← mul_assoc, mul_comm (m _) (P.coeff s), mul_assoc, ← Finset.mul_sum]; ring,
      hmonom s hs, ← integral_const_mul]
    simp only [one_smul]

end CircleFourierDesign
end Papers.arxiv_2610_04136
