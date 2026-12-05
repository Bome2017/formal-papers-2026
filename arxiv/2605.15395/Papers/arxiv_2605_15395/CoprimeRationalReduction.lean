module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15395.MultivariateClasses

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial
import Papers.arxiv_2605_15395.BladtNielsenRationality
import Papers.arxiv_2605_15395.LeadingFactorization
import Papers.arxiv_2605_15395.RationalRayExtension
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# UFD Coprime Reduction, Origin Pole Exclusion, and Bladt--Nielsen Rationality

This module completes the Bladt--Nielsen projection-to-rationality characterization
(`\label{def-bn}`, lines 131–133) of Oscar Peralta, *Equivalence and Separation for Multivariate
Matrix-Exponential and Phase-Type Distribution Classes* (`arXiv:2605.15395`), in Lean with standard
axioms:

1. **UFD coprime reduction**:
   Cancelling the greatest common divisor `G` in the UFD `MvPolynomial (Fin n) ℝ` from the raw
   rational representation `(P_raw, Q_raw)` of `exists_raw_rational_of_isMVME` and extending across
   the zero locus of `G` by continuity yields coprime polynomials `(P₀, Q₀)` satisfying
   `jointLaplace μ s * eval s Q₀ = eval s P₀` on `nonnegOrthant n`.
2. **Pole exclusion at the origin (`eval 0 Q₀ ≠ 0`)**:
   Rotating coordinates so `Q₀` is monic up to a nonzero scalar in `X 0`, applying Gauss's lemma
   (`isRelPrime_map_fractionRing_of_isPrimitive`), resultants, and complex line analyticity of
   `w ↦ ∫ x, exp (-∑ j, (w * b j + v j) * x j) ∂μ` rules out `eval 0 Q₀ = 0`.
3. **Properness (`P₀.totalDegree ≤ Q₀.totalDegree`) and Bladt--Nielsen equivalence**:
   Boundedness `0 ≤ jointLaplace μ (t • a) ≤ 1` along positive rays forces
   `P₀.totalDegree ≤ Q₀.totalDegree`, proving `IsMVME.isRationalJointLaplace` and
   `isMVME_iff_isRationalJointLaplace`.

## Main declarations

* `Papers.«arxiv-2605.15395».IsMVME.isRationalJointLaplace`,
  `Papers.«arxiv-2605.15395».isMVME_iff_isRationalJointLaplace`.

## Source correspondence

* `MVME_MVPH_Final.tex`, Section 2 (`\label{sec-defs}`),
  Definition 2.4 (`\label{def-bn}`, lines 131–133):
  `IsMVME.isRationalJointLaplace`, `isMVME_iff_isRationalJointLaplace`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2605_15395

private lemma analyticOnNhd_complex_laplace_line {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hsupp : IsSupportedOnNonnegOrthant μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * ∑ j, x j)) μ)
    (b v : Fin n → ℝ) (hb : b ∈ nonnegOrthant n) (hv : v ∈ nonnegOrthant n) :
    let B_sum : ℝ := ∑ j, b j + 1
    let R : ℝ := θ / (2 * B_sum)
    AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∫ x : Fin n → ℝ,
        Complex.exp (-∑ j : Fin n, (w * (b j : ℂ) + (v j : ℂ)) * (x j : ℂ)) ∂μ)
      (Metric.ball (0 : ℂ) R) := by
  intro B_sum R
  let _ := hsupp.isProbabilityMeasure
  have hB_pos : 0 < B_sum := by
    have hnn : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ ↦ hb j
    linarith
  have hR_pos : 0 < R := div_pos hθ (by positivity)
  let r₀ : ℝ := R
  have hdiff :
      DifferentiableOn ℂ
        (fun w : ℂ ↦ ∫ x : Fin n → ℝ,
          Complex.exp (-∑ j : Fin n, (w * (b j : ℂ) + (v j : ℂ)) * (x j : ℂ)) ∂μ)
        (Metric.ball (0 : ℂ) r₀) := by
    intro w₀ hw₀
    have hw₀_lt : ‖w₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw₀
    let δ : ℝ := (r₀ - ‖w₀‖) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hw₀_lt)
    let r₁ : ℝ := (r₀ + ‖w₀‖) / 2
    have hr₁_lt : r₁ < r₀ := by dsimp [r₁]; linarith
    have hball_sub : ∀ w ∈ Metric.ball w₀ δ, ‖w‖ ≤ r₁ := by
      intro w hw
      have hw1 : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
        _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ δ + ‖w₀‖ := by linarith
        _ = r₁ := by dsimp [δ, r₁]; ring
    let η₁ : ℝ := (θ / 2) / B_sum
    have hη₁_pos : 0 < η₁ := div_pos (half_pos hθ) hB_pos
    let bound : (Fin n → ℝ) → ℝ := fun x ↦ η₁⁻¹ * Real.exp (θ * ∑ j, x j)
    have hdot_le : ∀ x ∈ nonnegOrthant n, b ⬝ᵥ x ≤ B_sum * ∑ j, x j := by
      intro x hx
      have hdot1 : b ⬝ᵥ x ≤ (∑ j, b j) * ∑ j, x j := by
        rw [dotProduct]
        calc ∑ j, b j * x j
            ≤ ∑ j, b j * (∑ i, x i) := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_univ j)) (hb j)
          _ = (∑ j, b j) * ∑ i, x i := (Finset.sum_mul _ _ _).symm
      have hsum_nn : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx j
      dsimp only [B_sum]
      nlinarith
    have hre_eq : ∀ (w : ℂ) (x : Fin n → ℝ),
        (-∑ j : Fin n, (w * (b j : ℂ) + (v j : ℂ)) * (x j : ℂ)).re =
          -w.re * (b ⬝ᵥ x) - v ⬝ᵥ x := by
      intro w x
      rw [Complex.neg_re, Complex.re_sum]
      have hterm : ∀ j : Fin n,
          ((w * (b j : ℂ) + (v j : ℂ)) * (x j : ℂ)).re =
            w.re * (b j * x j) + v j * x j := by
        intro j
        rw [add_mul, Complex.add_re, mul_assoc, Complex.mul_re, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      simp_rw [hterm, Finset.sum_add_distrib, dotProduct, Finset.mul_sum, neg_mul]
      rw [neg_add, Finset.sum_neg_distrib (s := Finset.univ), sub_eq_add_neg]
    have hsum_cont : ∀ (c : Fin n → ℂ),
        Continuous (fun x : Fin n → ℝ ↦ ∑ j : Fin n, c j * (x j : ℂ)) := by
      intro c
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_apply a))).add ih
    let F : ℂ → (Fin n → ℝ) → ℂ := fun w x ↦
      Complex.exp (-∑ j : Fin n, (w * (b j : ℂ) + (v j : ℂ)) * (x j : ℂ))
    let F' : ℂ → (Fin n → ℝ) → ℂ := fun w x ↦
      -((b ⬝ᵥ x : ℝ) : ℂ) * F w x
    have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) μ := fun w ↦
      (Complex.continuous_exp.comp (hsum_cont _).neg).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' w₀) μ :=
      ((Complex.continuous_ofReal.comp (continuous_const.dotProduct continuous_id)).neg.mul
        (Complex.continuous_exp.comp (hsum_cont _).neg)).aestronglyMeasurable
    have hint_w₀ : Integrable (F w₀) μ := by
      refine Integrable.mono' hint (hF_meas w₀) ?_
      filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
      rw [Complex.norm_exp, hre_eq]
      refine Real.exp_le_exp.mpr ?_
      have hdot_nn : 0 ≤ b ⬝ᵥ x := dotProduct_nonneg_of_mem_nonnegOrthant hb hx
      have hv_nn : 0 ≤ v ⬝ᵥ x := dotProduct_nonneg_of_mem_nonnegOrthant hv hx
      have hre_le : -w₀.re ≤ ‖w₀‖ := by
        have h := Complex.abs_re_le_norm w₀
        linarith [(abs_le.mp h).1]
      calc -w₀.re * (b ⬝ᵥ x) - v ⬝ᵥ x ≤ ‖w₀‖ * (b ⬝ᵥ x) := by
            nlinarith
        _ ≤ r₀ * (B_sum * ∑ j, x j) :=
            mul_le_mul hw₀_lt.le (hdot_le x hx) hdot_nn hR_pos.le
        _ ≤ θ * ∑ j, x j := by
            have hsum_nn : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ ↦ hx j
            have hr0_mul : r₀ * B_sum = θ / 2 := by
              dsimp only [r₀, R]
              field_simp [hB_pos.ne']
            rw [← mul_assoc, hr0_mul]
            nlinarith
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := F) (F' := F') (bound := bound) (Metric.ball_mem_nhds w₀ hδ_pos)
      (Eventually.of_forall hF_meas) hint_w₀ hF'_meas ?_ (hint.const_mul η₁⁻¹)
      (Eventually.of_forall fun x w _ ↦ ?_)).2.differentiableAt.differentiableWithinAt
    · filter_upwards [hsupp.ae_mem_nonnegOrthant] with x hx
      intro w hw
      have hw_le : ‖w‖ ≤ r₁ := hball_sub w hw
      have hdot_nn : 0 ≤ b ⬝ᵥ x := dotProduct_nonneg_of_mem_nonnegOrthant hb hx
      have hv_nn : 0 ≤ v ⬝ᵥ x := dotProduct_nonneg_of_mem_nonnegOrthant hv hx
      dsimp only [F', F]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hdot_nn, Complex.norm_exp,
        hre_eq]
      have hre_le : -w.re ≤ r₁ := by
        have h := Complex.abs_re_le_norm w
        have h2 := (abs_le.mp h).1
        linarith
      have hlin : η₁ * (b ⬝ᵥ x) ≤ Real.exp (η₁ * (b ⬝ᵥ x)) := by
        linarith [Real.add_one_le_exp (η₁ * (b ⬝ᵥ x))]
      have hr₁_mul : r₁ * B_sum ≤ θ / 2 := by
        have hr0_mul : r₀ * B_sum = θ / 2 := by
          dsimp only [r₀, R]
          field_simp [hB_pos.ne']
        nlinarith
      have hsum_exp : (η₁ + r₁) * (b ⬝ᵥ x) ≤ θ * ∑ j, x j := by
        have h1 : (η₁ + r₁) * B_sum ≤ θ := by
          dsimp only [η₁]
          rw [add_mul, div_mul_cancel₀ _ hB_pos.ne']
          linarith
        calc (η₁ + r₁) * (b ⬝ᵥ x)
            ≤ (η₁ + r₁) * (B_sum * ∑ j, x j) :=
              mul_le_mul_of_nonneg_left (hdot_le x hx) (by positivity)
          _ = ((η₁ + r₁) * B_sum) * ∑ j, x j := by ring
          _ ≤ θ * ∑ j, x j :=
              mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun j _ ↦ hx j)
      calc (b ⬝ᵥ x) * Real.exp (-w.re * (b ⬝ᵥ x) - v ⬝ᵥ x)
          ≤ (b ⬝ᵥ x) * Real.exp (r₁ * (b ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith)) hdot_nn
        _ = η₁⁻¹ * ((η₁ * (b ⬝ᵥ x)) * Real.exp (r₁ * (b ⬝ᵥ x))) := by
            field_simp [hη₁_pos.ne']
        _ ≤ η₁⁻¹ * (Real.exp (η₁ * (b ⬝ᵥ x)) * Real.exp (r₁ * (b ⬝ᵥ x))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le) (inv_nonneg.mpr hη₁_pos.le)
        _ = η₁⁻¹ * Real.exp ((η₁ + r₁) * (b ⬝ᵥ x)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ bound x :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_exp) (inv_nonneg.mpr hη₁_pos.le)
    · dsimp only [F, F']
      have hsum_deriv :
          HasDerivAt (fun w : ℂ ↦ -∑ j : Fin n, (w * (b j : ℂ) + (v j : ℂ)) * (x j : ℂ))
            (-((b ⬝ᵥ x : ℝ) : ℂ)) w := by
        have h1 :
            (fun w : ℂ ↦ -∑ j : Fin n, (w * (b j : ℂ) + (v j : ℂ)) * (x j : ℂ)) =
              fun w : ℂ ↦ -w * ((b ⬝ᵥ x : ℝ) : ℂ) - ((v ⬝ᵥ x : ℝ) : ℂ) := by
          funext w
          simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, dotProduct,
            Complex.ofReal_sum, Complex.ofReal_mul]
          ring
        rw [h1]
        simpa using (((hasDerivAt_id w).neg.mul_const ((b ⬝ᵥ x : ℝ) : ℂ)).sub_const
          ((v ⬝ᵥ x : ℝ) : ℂ))
      simpa [mul_comm] using hsum_deriv.cexp
  exact hdiff.analyticOnNhd Metric.isOpen_ball

private lemma isRelPrime_map_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {q p : R[X]} (hq_ne0 : q ≠ 0)
    (hrel : IsRelPrime q p) :
    IsRelPrime (q.map (algebraMap R (FractionRing R))) (p.map (algebraMap R (FractionRing R))) := by
  have hqK_ne0 : q.map (algebraMap R (FractionRing R)) ≠ 0 := by
    intro h0
    apply hq_ne0
    exact Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))
      (by simpa using h0)
  rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hqK_ne0]
  intro π hπ_q hπ_p hπ_prime
  have hπ_ne0 : π ≠ 0 := hπ_prime.ne_zero
  have hcoeff_frac : ∀ i : ℕ, ∃ num : R, ∃ den : R, den ≠ 0 ∧
      π.coeff i * algebraMap R (FractionRing R) den =
        algebraMap R (FractionRing R) num := by
    intro i
    obtain ⟨num, den, hden, hdiv⟩ := IsFractionRing.div_surjective (A := R) (π.coeff i)
    refine ⟨num, den, nonZeroDivisors.ne_zero hden, ?_⟩
    have hdenK : algebraMap R (FractionRing R) den ≠ 0 :=
      ((injective_iff_map_eq_zero _).mp (IsFractionRing.injective R (FractionRing R)) _).mt
        (nonZeroDivisors.ne_zero hden)
    exact ((div_eq_iff hdenK).mp hdiv).symm
  choose num den hden_ne0 hcoeff_eq using hcoeff_frac
  let D : R := ∏ i ∈ Finset.range (π.natDegree + 1), den i
  have hD_ne0 : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden_ne0 i
  have hD_dvd : ∀ i ∈ Finset.range (π.natDegree + 1),
      ∃ c_i : R, algebraMap R (FractionRing R) D * π.coeff i =
        algebraMap R (FractionRing R) c_i := by
    intro i hi
    have hsplit : D = den i * ∏ j ∈ (Finset.range (π.natDegree + 1)).erase i, den j :=
      (Finset.mul_prod_erase _ _ hi).symm
    refine ⟨num i * ∏ j ∈ (Finset.range (π.natDegree + 1)).erase i, den j, ?_⟩
    calc algebraMap R (FractionRing R) D * π.coeff i
        = (π.coeff i * algebraMap R (FractionRing R) (den i)) *
            algebraMap R (FractionRing R)
              (∏ j ∈ (Finset.range (π.natDegree + 1)).erase i, den j) := by
          rw [hsplit, map_mul]; ring
      _ = algebraMap R (FractionRing R)
            (num i * ∏ j ∈ (Finset.range (π.natDegree + 1)).erase i, den j) := by
          rw [hcoeff_eq i, ← map_mul]
  choose c_coeff hc_coeff using hD_dvd
  let g₀ : R[X] := ∑ i ∈ Finset.range (π.natDegree + 1),
    if hi : i ∈ Finset.range (π.natDegree + 1) then Polynomial.monomial i (c_coeff i hi) else 0
  have hg₀_map :
      g₀.map (algebraMap R (FractionRing R)) =
        Polynomial.C (algebraMap R (FractionRing R) D) * π := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [g₀]
    change algebraMap R (FractionRing R) ((Polynomial.lcoeff R k) _) = _
    rw [map_sum]
    by_cases hk : k ∈ Finset.range (π.natDegree + 1)
    · rw [Finset.sum_eq_single k]
      · simp [hk, hc_coeff k hk]
      · intro i _ hik
        split_ifs
        simp [Polynomial.coeff_monomial, hik]
      · intro hnot
        exact absurd hk hnot
    · have hk_gt : π.natDegree < k := by
        rw [Finset.mem_range, not_lt] at hk
        exact hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, mul_zero, Finset.sum_eq_zero, map_zero]
      intro i hi
      have hik : i ≠ k := by
        have := Finset.mem_range.mp hi
        omega
      split_ifs
      simp [Polynomial.coeff_monomial, hik]
  have hg₀_ne0 : g₀ ≠ 0 := by
    intro hg0
    rw [hg0, Polynomial.map_zero, eq_comm, mul_eq_zero, Polynomial.C_eq_zero] at hg₀_map
    rcases hg₀_map with hD0 | hπ0
    · exact hD_ne0 ((injective_iff_map_eq_zero _).mp
        (IsFractionRing.injective R (FractionRing R)) _ hD0)
    · exact hπ_ne0 hπ0
  obtain ⟨factors, hfactors_prime, hassoc⟩ :=
    UniqueFactorizationMonoid.exists_prime_factors g₀ hg₀_ne0
  have hprod_dvd :
      π ∣ (factors.map (Polynomial.map (algebraMap R (FractionRing R)))).prod := by
    have hmap_assoc :
        Associated ((factors.map (Polynomial.map (algebraMap R (FractionRing R)))).prod)
          (g₀.map (algebraMap R (FractionRing R))) := by
      simpa [Polynomial.coe_mapRingHom, MonoidHom.map_multiset_prod] using
        hassoc.map (Polynomial.mapRingHom (algebraMap R (FractionRing R))).toMonoidHom
    exact dvd_trans
      ⟨Polynomial.C (algebraMap R (FractionRing R) D), by rw [hg₀_map, mul_comm]⟩
      hmap_assoc.symm.dvd
  have hex_u : ∃ u ∈ factors, π ∣ u.map (algebraMap R (FractionRing R)) := by
    clear hfactors_prime hassoc
    induction factors using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero] at hprod_dvd
      exact absurd (isUnit_of_dvd_one hprod_dvd) hπ_prime.not_isUnit
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons] at hprod_dvd
      rcases hπ_prime.dvd_or_dvd hprod_dvd with hpa | hps
      · exact ⟨a, Multiset.mem_cons_self a s, hpa⟩
      · obtain ⟨u, hu_mem, hpu⟩ := ih hps
        exact ⟨u, Multiset.mem_cons_of_mem hu_mem, hpu⟩
  obtain ⟨u, hu_mem, hπ_dvd_uK⟩ := hex_u
  have hu_prime : Prime u := hfactors_prime u hu_mem
  have hu_irr : Irreducible u := hu_prime.irreducible
  have hu_deg_pos : 1 ≤ u.natDegree := by
    by_contra hdeg0
    have hdeg_eq : u.natDegree = 0 := by omega
    have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_eq
    have hu0 : u.coeff 0 ≠ 0 := fun h0 ↦ hu_prime.ne_zero (by rw [huC, h0, map_zero])
    have huK_unit : IsUnit (u.map (algebraMap R (FractionRing R))) := by
      rw [huC, Polynomial.map_C, Polynomial.isUnit_C]
      exact IsUnit.mk0 _ ((injective_iff_map_eq_zero _).mp
        (IsFractionRing.injective R (FractionRing R)) _ |>.mt hu0)
    exact hπ_prime.not_isUnit (isUnit_of_dvd_unit hπ_dvd_uK huK_unit)
  have hu_prim : u.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rcases hr with ⟨w, rfl⟩
    rcases hu_irr.isUnit_or_isUnit rfl with hCr | hw
    · exact Polynomial.isUnit_C.mp hCr
    · have hdegw : w.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hw
      have hdegCw : (Polynomial.C r * w).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (calc
          (Polynomial.C r * w).natDegree ≤ (Polynomial.C r).natDegree + w.natDegree :=
            Polynomial.natDegree_mul_le
          _ = 0 := by simp [hdegw])
      omega
  have huK_irr : Irreducible (u.map (algebraMap R (FractionRing R))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hu_prim).mp hu_irr
  have huK_assoc_π : Associated π (u.map (algebraMap R (FractionRing R))) :=
    Irreducible.associated_of_dvd hπ_prime.irreducible huK_irr hπ_dvd_uK
  have hu_dvd_q : u ∣ q :=
    hu_prim.dvd_of_fraction_map_dvd_fraction_map (huK_assoc_π.symm.dvd.trans hπ_q)
  have hu_dvd_p : u ∣ p :=
    hu_prim.dvd_of_fraction_map_dvd_fraction_map (huK_assoc_π.symm.dvd.trans hπ_p)
  exact hu_prime.not_isUnit (hrel hu_dvd_q hu_dvd_p)

private theorem isRationalJointLaplace_of_isMVME {n : ℕ}
    {μ : Measure (Fin n → ℝ)} (hμ : IsMVME μ) :
    IsRationalJointLaplace μ := by
  by_cases hn0 : n = 0
  · subst hn0
    let _ := hμ.1.isProbabilityMeasure
    refine ⟨hμ.1, 1, 1, by simp, by simp, fun s _ _ ↦ ?_⟩
    rw [Subsingleton.elim s 0, jointLaplace_zero]
    simp
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  obtain ⟨θ, hθ, hint⟩ := exists_pos_integrable_exp_sum hn hμ
  obtain ⟨P_raw, Q_raw, hQ_raw_ne0, hray_raw⟩ := exists_raw_rational_of_isMVME hn hμ hθ hint
  have hglobal_raw : ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
      jointLaplace μ s * MvPolynomial.eval s Q_raw = MvPolynomial.eval s P_raw :=
    eq_on_nonnegOrthant_of_ray_small hμ.1 hθ hint hray_raw
  obtain ⟨Q₀, P₀, G, hrel, hGQ, hGP⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors Q_raw hQ_raw_ne0 P_raw
  have hG_ne0 : G ≠ 0 := left_ne_zero_of_mul (hGQ.symm ▸ hQ_raw_ne0)
  have hQ₀_ne0 : Q₀ ≠ 0 := right_ne_zero_of_mul (hGQ.symm ▸ hQ_raw_ne0)
  let U_pos : Set (Fin n → ℝ) := {x | ∀ j, 0 < x j}
  have hU_open : IsOpen U_pos := by
    have hEq : U_pos = ⋂ j : Fin n, (fun x : Fin n → ℝ ↦ x j) ⁻¹' Set.Ioi 0 := by
      ext x; simp [U_pos]
    rw [hEq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (continuous_apply j)
  have hglobal_red : ∀ s : Fin n → ℝ, s ∈ nonnegOrthant n →
      jointLaplace μ s * MvPolynomial.eval s Q₀ = MvPolynomial.eval s P₀ := by
    intro s hs
    have hseq_exists : ∀ k : ℕ, ∃ y : Fin n → ℝ,
        y ∈ nonnegOrthant n ∧ MvPolynomial.eval y G ≠ 0 ∧
          y ∈ Metric.ball (s + ((1 / ((k : ℝ) + 1)) • (1 : Fin n → ℝ))) (1 / ((k : ℝ) + 1)) := by
      intro k
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε_pos : 0 < ε := by positivity
      let c_k : Fin n → ℝ := s + ε • (1 : Fin n → ℝ)
      have hck_pos : c_k ∈ U_pos := fun j ↦ by
        have := hs j
        simp only [c_k, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith
      obtain ⟨y, hyW, hyG⟩ := exists_eval_ne_zero_of_isOpen_nonempty hG_ne0
        (hU_open.inter Metric.isOpen_ball) ⟨c_k, hck_pos, Metric.mem_ball_self hε_pos⟩
      exact ⟨y, fun j ↦ (hyW.1 j).le, hyG, hyW.2⟩
    choose y hy_orth hyG hy_ball using hseq_exists
    have hy_eq : ∀ k : ℕ,
        jointLaplace μ (y k) * MvPolynomial.eval (y k) Q₀ = MvPolynomial.eval (y k) P₀ := by
      intro k
      have h1 := hglobal_raw (y k) (hy_orth k)
      rw [← hGQ, ← hGP, map_mul, map_mul] at h1
      have h2 : MvPolynomial.eval (y k) G * (jointLaplace μ (y k) * MvPolynomial.eval (y k) Q₀) =
          MvPolynomial.eval (y k) G * MvPolynomial.eval (y k) P₀ := by linarith
      exact mul_left_cancel₀ (hyG k) h2
    have hy_tend : Tendsto y atTop (𝓝 s) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
      refine (eventually_ge_atTop N).mono fun k hk ↦ ?_
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε_lt : ε < δ / 2 := by
        dsimp only [ε]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have hN_mul : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
        nlinarith
      have hd1 : dist (y k) (s + ε • (1 : Fin n → ℝ)) < ε := by
        simpa [ε, Metric.mem_ball] using hy_ball k
      have hd2 : dist (s + ε • (1 : Fin n → ℝ)) s ≤ ε := by
        have hε_pos : 0 < ε := by positivity
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
        have h1_norm : ‖(1 : Fin n → ℝ)‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro j; simp
        nlinarith
      calc dist (y k) s ≤ dist (y k) (s + ε • (1 : Fin n → ℝ)) + dist (s + ε • (1 : Fin n → ℝ)) s :=
            dist_triangle _ _ _
        _ < ε + ε := add_lt_add_of_lt_of_le hd1 hd2
        _ < δ := by linarith
    have hcont_lhs : ContinuousWithinAt
        (fun x ↦ jointLaplace μ x * MvPolynomial.eval x Q₀) (nonnegOrthant n) s :=
      (hμ.1.continuousOn_jointLaplace s hs).mul (MvPolynomial.continuous_eval Q₀).continuousWithinAt
    have hcont_rhs : ContinuousWithinAt (fun x ↦ MvPolynomial.eval x P₀) (nonnegOrthant n) s :=
      (MvPolynomial.continuous_eval P₀).continuousWithinAt
    have htend_within : Tendsto y atTop (𝓝[nonnegOrthant n] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tend
        (Eventually.of_forall hy_orth)
    exact tendsto_nhds_unique ((hcont_lhs.tendsto.comp htend_within).congr fun k ↦ hy_eq k)
      (hcont_rhs.tendsto.comp htend_within)
  have hQ₀_zero_ne : MvPolynomial.eval 0 Q₀ ≠ 0 := by
    intro hQ₀_0
    have hP₀_0 : MvPolynomial.eval 0 P₀ = 0 := by
      let _ := hμ.1.isProbabilityMeasure
      have h0 := hglobal_red 0 (zero_mem_nonnegOrthant n)
      rw [jointLaplace_zero, one_mul, hQ₀_0] at h0
      exact h0.symm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hleadQ_ne0 : leadingHomogeneousPart Q₀ ≠ 0 :=
      (leadingHomogeneousPart_eq_zero_iff Q₀).not.mpr hQ₀_ne0
    obtain ⟨b, hb_pos, hb_lead_ne0⟩ :=
      exists_eval_ne_zero_of_isOpen_nonempty hleadQ_ne0 hU_open ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
    have hb0_ne0 : b 0 ≠ 0 := (hb_pos 0).ne'
    let f_fwd : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ :=
      Fin.cons (MvPolynomial.C (b 0) * MvPolynomial.X 0)
        (fun i : Fin m ↦ MvPolynomial.C (b i.succ) * MvPolynomial.X 0 + MvPolynomial.X i.succ)
    let f_inv : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ :=
      Fin.cons (MvPolynomial.C (b 0)⁻¹ * MvPolynomial.X 0)
        (fun i : Fin m ↦
          MvPolynomial.X i.succ - MvPolynomial.C (b i.succ * (b 0)⁻¹) * MvPolynomial.X 0)
    have hleft_inv : (MvPolynomial.aeval f_inv).comp (MvPolynomial.aeval f_fwd) =
        AlgHom.id ℝ (MvPolynomial (Fin (m + 1)) ℝ) := by
      refine MvPolynomial.algHom_ext (Fin.cases ?_ ?_)
      · simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, f_fwd,
          Fin.cons_zero, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          f_inv, AlgHom.id_apply]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hb0_ne0, map_one, one_mul]
      · intro i
        simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, f_fwd,
          Fin.cons_succ, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          f_inv, Fin.cons_zero, AlgHom.id_apply]
        ring
    have hright_inv : (MvPolynomial.aeval f_fwd).comp (MvPolynomial.aeval f_inv) =
        AlgHom.id ℝ (MvPolynomial (Fin (m + 1)) ℝ) := by
      refine MvPolynomial.algHom_ext (Fin.cases ?_ ?_)
      · simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, f_inv,
          Fin.cons_zero, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          f_fwd, AlgHom.id_apply]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb0_ne0, map_one, one_mul]
      · intro i
        simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, f_inv,
          Fin.cons_succ, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          f_fwd, Fin.cons_zero, AlgHom.id_apply]
        calc MvPolynomial.C (b i.succ) * MvPolynomial.X 0 + MvPolynomial.X i.succ -
              MvPolynomial.C (b i.succ) * MvPolynomial.C (b 0)⁻¹ *
                (MvPolynomial.C (b 0) * MvPolynomial.X 0)
            = MvPolynomial.C (b i.succ) * MvPolynomial.X 0 + MvPolynomial.X i.succ -
                MvPolynomial.C (b i.succ) *
                  ((MvPolynomial.C (b 0)⁻¹ * MvPolynomial.C (b 0)) * MvPolynomial.X 0) := by ring
          _ = MvPolynomial.C (b i.succ) * MvPolynomial.X 0 + MvPolynomial.X i.succ -
                MvPolynomial.C (b i.succ) * MvPolynomial.X 0 := by
              rw [← map_mul, inv_mul_cancel₀ hb0_ne0, map_one, one_mul]
          _ = MvPolynomial.X i.succ := by ring
    let Φ : MvPolynomial (Fin (m + 1)) ℝ ≃ₐ[ℝ] MvPolynomial (Fin (m + 1)) ℝ :=
      AlgEquiv.ofAlgHom (MvPolynomial.aeval f_fwd) (MvPolynomial.aeval f_inv)
        hright_inv hleft_inv
    have hΦ_eval : ∀ (F : MvPolynomial (Fin (m + 1)) ℝ) (w : ℝ) (y' : Fin m → ℝ),
        MvPolynomial.eval (Fin.cons w y') (Φ F) =
          MvPolynomial.eval (w • b + Fin.cons 0 y') F := by
      intro F w y'
      have hhom :
          (MvPolynomial.eval (Fin.cons w y')).comp (Φ.toAlgHom.toRingHom) =
            MvPolynomial.eval (w • b + Fin.cons 0 y') := by
        refine MvPolynomial.ringHom_ext (fun r ↦ by simp [Φ]) (Fin.cases ?_ ?_)
        · simp [Φ, f_fwd, mul_comm]
        · intro i
          simp [Φ, f_fwd, mul_comm]
      exact DFunLike.congr_fun hhom F
    have hf_hom : ∀ j : Fin (m + 1), (f_fwd j).IsHomogeneous 1 :=
      Fin.cases (MvPolynomial.isHomogeneous_C_mul_X (b 0) 0) fun i ↦
        (MvPolynomial.isHomogeneous_C_mul_X (b i.succ) 0).add
          (MvPolynomial.isHomogeneous_X ℝ i.succ)
    have hΦ_hom : ∀ {k : ℕ} {F : MvPolynomial (Fin (m + 1)) ℝ},
        F.IsHomogeneous k → (Φ F).IsHomogeneous k := by
      intro k F hF
      simpa [Φ] using hF.aeval f_fwd hf_hom
    have hΦ_deg : ∀ F : MvPolynomial (Fin (m + 1)) ℝ, (Φ F).totalDegree = F.totalDegree := by
      intro F
      have hle : ∀ G : MvPolynomial (Fin (m + 1)) ℝ, (Φ G).totalDegree ≤ G.totalDegree := by
        intro G
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G, map_sum]
        have hsum_deg : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin (m + 1)) ℝ),
            (∑ k ∈ s, f k).totalDegree ≤ s.sup fun k ↦ (f k).totalDegree := by
          intro s f
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sup_insert]
            exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)
        refine (hsum_deg _ _).trans (Finset.sup_le fun k hk ↦ ?_)
        have hle_k : k ≤ G.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact ((hΦ_hom (MvPolynomial.homogeneousComponent_isHomogeneous k G)).totalDegree_le).trans
          hle_k
      refine le_antisymm (hle F) ?_
      have hΦsymm_le : ∀ G : MvPolynomial (Fin (m + 1)) ℝ,
          (Φ.symm G).totalDegree ≤ G.totalDegree := by
        intro G
        have hf_inv_hom : ∀ j : Fin (m + 1), (f_inv j).IsHomogeneous 1 :=
          Fin.cases (MvPolynomial.isHomogeneous_C_mul_X (b 0)⁻¹ 0) fun i ↦
            (MvPolynomial.isHomogeneous_X ℝ i.succ).sub
              (MvPolynomial.isHomogeneous_C_mul_X (b i.succ * (b 0)⁻¹) 0)
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G, map_sum]
        have hsum_deg : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin (m + 1)) ℝ),
            (∑ k ∈ s, f k).totalDegree ≤ s.sup fun k ↦ (f k).totalDegree := by
          intro s f
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sup_insert]
            exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)
        refine (hsum_deg _ _).trans (Finset.sup_le fun k hk ↦ ?_)
        have hle_k : k ≤ G.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hhom_inv : (Φ.symm (MvPolynomial.homogeneousComponent k G)).IsHomogeneous k := by
          simpa [Φ] using
            (MvPolynomial.homogeneousComponent_isHomogeneous k G).aeval f_inv hf_inv_hom
        exact hhom_inv.totalDegree_le.trans hle_k
      calc F.totalDegree = (Φ.symm (Φ F)).totalDegree := by simp
        _ ≤ (Φ F).totalDegree := hΦsymm_le (Φ F)
    let ψ := MvPolynomial.finSuccEquiv ℝ m
    let q_poly : Polynomial (MvPolynomial (Fin m) ℝ) := ψ (Φ Q₀)
    let p_poly : Polynomial (MvPolynomial (Fin m) ℝ) := ψ (Φ P₀)
    let d : ℕ := Q₀.totalDegree
    have hq_deg_le : q_poly.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      by_contra hcoeff_ne0
      have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (Φ Q₀) i hcoeff_ne0
      rw [hΦ_deg Q₀] at hle
      dsimp only [d] at hi
      omega
    have hq_coeff_d :
        q_poly.coeff d = MvPolynomial.C (MvPolynomial.eval b (leadingHomogeneousPart Q₀)) := by
      have hconst : ∃ r : ℝ, q_poly.coeff d = MvPolynomial.C r := by
        by_cases hc0 : q_poly.coeff d = 0
        · exact ⟨0, by rw [hc0, map_zero]⟩
        · have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (Φ Q₀) d hc0
          rw [hΦ_deg Q₀] at hle
          have hdeg0 : (q_poly.coeff d).totalDegree = 0 := by
            have hd_le : (q_poly.coeff d).totalDegree + d ≤ d := hle
            omega
          rw [MvPolynomial.totalDegree_zero_iff_isHomogeneous] at hdeg0
          exact ⟨(q_poly.coeff d).coeff 0,
            by simpa using (MvPolynomial.homogeneousComponent_eq_self hdeg0).symm⟩
      obtain ⟨r, hr⟩ := hconst
      have heval_poly : ∀ w : ℝ,
          (Polynomial.map (MvPolynomial.eval 0) q_poly).eval w =
            MvPolynomial.eval (w • b) Q₀ := by
        intro w
        have h1 := MvPolynomial.eval_eq_eval_mv_eval' (0 : Fin m → ℝ) w (Φ Q₀)
        have h0_cons : (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) (0 : Fin m → ℝ)) = 0 := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        rw [← h1, hΦ_eval, h0_cons, add_zero]
      have heval_sum : ∀ w : ℝ,
          MvPolynomial.eval (w • b) Q₀ =
            ∑ k ∈ Finset.range (d + 1),
              MvPolynomial.eval b (MvPolynomial.homogeneousComponent k Q₀) * w ^ k := by
        intro w
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent Q₀]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(MvPolynomial.homogeneousComponent_isHomogeneous k Q₀).eval_smul,
          mul_comm]
      let U1 : Polynomial ℝ := Polynomial.map (MvPolynomial.eval 0) q_poly
      let U2 : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1),
        Polynomial.monomial k (MvPolynomial.eval b (MvPolynomial.homogeneousComponent k Q₀))
      have hU_eq : U1 = U2 := by
        refine Polynomial.funext fun w ↦ ?_
        rw [heval_poly w, heval_sum w]
        change _ = (Polynomial.evalRingHom w) U2
        simp [U2, Polynomial.eval_monomial]
      have hcoeff_eq := congrArg (fun p : Polynomial ℝ ↦ p.coeff d) hU_eq
      have hU1_d : U1.coeff d = r := by
        simp [U1, Polynomial.coeff_map, hr]
      have hU2_d : U2.coeff d = MvPolynomial.eval b (leadingHomogeneousPart Q₀) := by
        dsimp only [U2]
        change (Polynomial.lcoeff ℝ d) _ = _
        rw [map_sum, Finset.sum_eq_single d]
        · simp [leadingHomogeneousPart_def, d]
        · intro k _ hkd
          simp [Polynomial.coeff_monomial, hkd]
        · intro hd_not
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd_not
      rw [hU1_d, hU2_d] at hcoeff_eq
      rw [hr, hcoeff_eq]
    have hq_natDeg : q_poly.natDegree = d := by
      refine le_antisymm hq_deg_le (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [hq_coeff_d, MvPolynomial.C_ne_zero]
      exact hb_lead_ne0
    have hq_lead : q_poly.leadingCoeff =
        MvPolynomial.C (MvPolynomial.eval b (leadingHomogeneousPart Q₀)) := by
      rw [Polynomial.leadingCoeff, hq_natDeg, hq_coeff_d]
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      have hQ₀_const : Q₀ = MvPolynomial.C (Q₀.coeff 0) := by
        have hhom0 : Q₀.IsHomogeneous 0 :=
          (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (m + 1))).mp hd_eq
        simpa using (MvPolynomial.homogeneousComponent_eq_self hhom0).symm
      have h0_eq : Q₀.coeff 0 = 0 := by
        have h1 := congrArg (MvPolynomial.eval 0) hQ₀_const
        rw [MvPolynomial.eval_C, hQ₀_0] at h1
        exact h1.symm
      rw [h0_eq, map_zero] at hQ₀_const
      exact hQ₀_ne0 hQ₀_const
    have hq_poly_ne0 : q_poly ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : Polynomial (MvPolynomial (Fin m) ℝ) ↦ p.coeff d) h0
      rw [Polynomial.coeff_zero, hq_coeff_d] at h1
      exact hb_lead_ne0 (MvPolynomial.C_eq_zero.mp h1)
    have hrel_qp : IsRelPrime q_poly p_poly := by
      have hrel_Φ : IsRelPrime (Φ Q₀) (Φ P₀) := by
        intro z hzq hzp
        have hzq0 : Φ.symm z ∣ Q₀ := by
          rcases hzq with ⟨w, hw⟩
          exact ⟨Φ.symm w, by simpa using congrArg Φ.symm hw⟩
        have hzp0 : Φ.symm z ∣ P₀ := by
          rcases hzp with ⟨w, hw⟩
          exact ⟨Φ.symm w, by simpa using congrArg Φ.symm hw⟩
        have hu := hrel hzq0 hzp0
        simpa using IsUnit.map Φ hu
      intro z hzq hzp
      have hzq1 : ψ.symm z ∣ Φ Q₀ := by
        rcases hzq with ⟨w, hw⟩
        exact ⟨ψ.symm w, by simpa [q_poly] using congrArg ψ.symm hw⟩
      have hzp1 : ψ.symm z ∣ Φ P₀ := by
        rcases hzp with ⟨w, hw⟩
        exact ⟨ψ.symm w, by simpa [p_poly] using congrArg ψ.symm hw⟩
      have hu := hrel_Φ hzq1 hzp1
      simpa using IsUnit.map ψ hu
    let A := MvPolynomial (Fin m) ℝ
    let K := FractionRing A
    have hcop_K : IsCoprime (q_poly.map (algebraMap A K)) (p_poly.map (algebraMap A K)) :=
      (isRelPrime_map_fractionRing hq_poly_ne0 hrel_qp).isCoprime
    let Res : A := q_poly.resultant p_poly
    have hRes_ne0 : Res ≠ 0 := by
      intro hRes0
      have hmap0 : algebraMap A K Res = 0 := by rw [hRes0, map_zero]
      dsimp only [Res] at hmap0
      rw [← Polynomial.resultant_map_map q_poly p_poly q_poly.natDegree p_poly.natDegree
        (algebraMap A K),
        ← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A K),
        ← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A K)] at hmap0
      exact Polynomial.resultant_ne_zero _ _ hcop_K hmap0
    obtain ⟨u_poly, v_poly, _, _, hbezout⟩ :=
      Polynomial.exists_mul_add_mul_eq_C_resultant q_poly p_poly le_rfl le_rfl
        (Or.inl (by omega))
    let B_sum : ℝ := ∑ j, b j + 1
    have hB_pos : 0 < B_sum := by
      have hnn : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ ↦ (hb_pos j).le
      linarith
    let R_w : ℝ := θ / (2 * B_sum)
    have hRw_pos : 0 < R_w := div_pos hθ (by positivity)
    let U_m : Set (Fin m → ℝ) := {y | ∀ i, 0 < y i}
    have hUm_open : IsOpen U_m := by
      have hEq : U_m = ⋂ i : Fin m, (fun y : Fin m → ℝ ↦ y i) ⁻¹' Set.Ioi 0 := by
        ext y; simp [U_m]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
    obtain ⟨y₁, hy₁_pos, hy₁_Res⟩ :=
      exists_eval_ne_zero_of_isOpen_nonempty hRes_ne0 hUm_open ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
    let rayHom : MvPolynomial (Fin m) ℝ →+* Polynomial ℝ :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (y₁ i) * Polynomial.X)
    let resRay : Polynomial ℝ := rayHom Res
    have hresRay_eval : ∀ ε : ℝ, resRay.eval ε = MvPolynomial.eval (ε • y₁) Res := by
      intro ε
      have hhom : (Polynomial.evalRingHom ε).comp rayHom = MvPolynomial.eval (ε • y₁) := by
        refine MvPolynomial.ringHom_ext
          (fun r ↦ by simp only [RingHom.coe_comp, Function.comp_apply, rayHom,
            MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom, Polynomial.eval_C,
            MvPolynomial.eval_C])
          (fun i ↦ by simp only [RingHom.coe_comp, Function.comp_apply, rayHom,
            MvPolynomial.eval₂Hom_X', Polynomial.coe_evalRingHom, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, Pi.smul_apply,
            smul_eq_mul, mul_comm])
      exact DFunLike.congr_fun hhom Res
    have hresRay_ne0 : resRay ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) h0
      rw [hresRay_eval 1, one_smul, Polynomial.eval_zero] at h1
      exact hy₁_Res h1
    let c_lead : ℝ := MvPolynomial.eval b (leadingHomogeneousPart Q₀)
    let q_const_ray : Polynomial ℝ := rayHom (q_poly.coeff 0)
    have hq_const_eval : ∀ ε : ℝ,
        q_const_ray.eval ε = MvPolynomial.eval (Fin.cons 0 (ε • y₁)) Q₀ := by
      intro ε
      have hhom : (Polynomial.evalRingHom ε).comp rayHom = MvPolynomial.eval (ε • y₁) := by
        refine MvPolynomial.ringHom_ext
          (fun r ↦ by simp only [RingHom.coe_comp, Function.comp_apply, rayHom,
            MvPolynomial.eval₂Hom_C, Polynomial.coe_evalRingHom, Polynomial.eval_C,
            MvPolynomial.eval_C])
          (fun i ↦ by simp only [RingHom.coe_comp, Function.comp_apply, rayHom,
            MvPolynomial.eval₂Hom_X', Polynomial.coe_evalRingHom, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, Pi.smul_apply,
            smul_eq_mul, mul_comm])
      have h1 : q_const_ray.eval ε = MvPolynomial.eval (ε • y₁) (q_poly.coeff 0) :=
        DFunLike.congr_fun hhom (q_poly.coeff 0)
      have h2 := MvPolynomial.eval_eq_eval_mv_eval' (ε • y₁) 0 (Φ Q₀)
      rw [hΦ_eval, zero_smul, zero_add] at h2
      rw [h1, ← Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero]
      exact h2.symm
    have hq_const_zero : q_const_ray.eval 0 = 0 := by
      rw [hq_const_eval 0, zero_smul]
      have hcons0 : (Fin.cons (0 : ℝ) (0 : Fin m → ℝ) : Fin (m + 1) → ℝ) = 0 := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      rw [hcons0, hQ₀_0]
    have hq_const_cont : Continuous fun ε : ℝ ↦ |q_const_ray.eval ε| / |c_lead| :=
      (q_const_ray.continuous.abs).div_const _
    have hlim0 : (|q_const_ray.eval 0| / |c_lead|) < R_w ^ d := by
      rw [hq_const_zero, abs_zero, zero_div]
      exact pow_pos hRw_pos d
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.mem_nhds_iff.mp ((isOpen_Iio.preimage hq_const_cont).mem_nhds hlim0)
    let N_roots : ℕ := resRay.roots.card + 1
    have hex_ε : ∃ k ∈ Finset.range N_roots,
        let ε : ℝ := min (1 / 2) (δ / 2) / ((k : ℝ) + 1)
        MvPolynomial.eval (ε • y₁) Res ≠ 0 := by
      by_contra hall
      push Not at hall
      let ε_fn : ℕ → ℝ := fun k ↦ min (1 / 2) (δ / 2) / ((k : ℝ) + 1)
      have hε_inj : Function.Injective ε_fn := by
        intro k₁ k₂ hEq
        dsimp only [ε_fn] at hEq
        have hnum_ne : min (1 / 2) (δ / 2) ≠ 0 := (lt_min (by norm_num) (half_pos hδ_pos)).ne'
        have hden : ((k₁ : ℝ) + 1) = ((k₂ : ℝ) + 1) := by
          have := mul_left_cancel₀ hnum_ne (by
            calc min (1 / 2) (δ / 2) * ((k₁ : ℝ) + 1)⁻¹
                = min (1 / 2) (δ / 2) / ((k₁ : ℝ) + 1) := (div_eq_mul_inv _ _).symm
              _ = min (1 / 2) (δ / 2) / ((k₂ : ℝ) + 1) := hEq
              _ = min (1 / 2) (δ / 2) * ((k₂ : ℝ) + 1)⁻¹ := div_eq_mul_inv _ _)
          exact inv_injective this
        exact Nat.cast_injective (add_right_cancel hden)
      have hsub_roots : (Finset.range N_roots).image ε_fn ⊆ resRay.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hresRay_ne0, Polynomial.IsRoot,
          hresRay_eval]
        simpa [ε_fn] using hall k hk
      have hcard := Finset.card_le_card hsub_roots
      rw [Finset.card_image_of_injective _ hε_inj, Finset.card_range] at hcard
      have hle_card : resRay.roots.toFinset.card ≤ resRay.roots.card :=
        Multiset.toFinset_card_le _
      dsimp only [N_roots] at hcard
      omega
    obtain ⟨k₀, _, hRes_ε⟩ := hex_ε
    let ε : ℝ := min (1 / 2) (δ / 2) / ((k₀ : ℝ) + 1)
    have hε_pos : 0 < ε := by
      have : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
      positivity
    have hε_lt_δ : ε < δ := by
      have h1 : ε ≤ min (1 / 2) (δ / 2) :=
        div_le_self (lt_min (by norm_num) (half_pos hδ_pos)).le
          (by linarith [Nat.cast_nonneg (α := ℝ) k₀])
      exact lt_of_le_of_lt (h1.trans (min_le_right _ _)) (half_lt_self hδ_pos)
    have hε_bound : |q_const_ray.eval ε| / |c_lead| < R_w ^ d :=
      hδ_ball (by
        simp [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le, hε_lt_δ])
    let y' : Fin m → ℝ := ε • y₁
    have hy'_pos : ∀ i : Fin m, 0 < y' i := fun i ↦ mul_pos hε_pos (hy₁_pos i)
    let ev_y' : A →+* ℝ := MvPolynomial.eval y'
    let qy : Polynomial ℝ := q_poly.map ev_y'
    let py : Polynomial ℝ := p_poly.map ev_y'
    have hqy_lead : qy.leadingCoeff = c_lead := by
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero]
      · dsimp only [ev_y']
        rw [hq_lead, MvPolynomial.eval_C]
      · dsimp only [ev_y']
        rw [hq_lead, MvPolynomial.eval_C]
        exact hb_lead_ne0
    have hqy_deg : qy.natDegree = d := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero]
      · exact hq_natDeg
      · dsimp only [ev_y']
        rw [hq_lead, MvPolynomial.eval_C]
        exact hb_lead_ne0
    let qℂ : Polynomial ℂ := qy.map (algebraMap ℝ ℂ)
    have hqℂ_splits : qℂ.Splits := IsAlgClosed.splits qℂ
    have hqℂ_deg : qℂ.natDegree = d := by
      rw [Polynomial.natDegree_map, hqy_deg]
    have hqℂ_lead : qℂ.leadingCoeff = (c_lead : ℂ) := by
      rw [Polynomial.leadingCoeff_map, hqy_lead]
      rfl
    have hroots_prod := hqℂ_splits.coeff_zero_eq_leadingCoeff_mul_prod_roots
    rw [hqℂ_deg, hqℂ_lead] at hroots_prod
    have hroots_card : qℂ.roots.card = d := by
      rw [← hqℂ_splits.natDegree_eq_card_roots, hqℂ_deg]
    have hex_root : ∃ w₀ ∈ qℂ.roots, ‖w₀‖ < R_w := by
      by_contra hno_small
      push Not at hno_small
      have hprod_ge : R_w ^ d ≤ ‖qℂ.roots.prod‖ := by
        rw [← hroots_card]
        generalize hs : qℂ.roots = s at hno_small
        clear hs
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons w s ih =>
          rw [Multiset.card_cons, pow_succ', Multiset.prod_cons, norm_mul]
          exact mul_le_mul (hno_small w (Multiset.mem_cons_self w s))
            (ih fun z hz ↦ hno_small z (Multiset.mem_cons_of_mem hz))
            (pow_nonneg hRw_pos.le _) (norm_nonneg _)
      have hnorm_c0 : ‖qℂ.coeff 0‖ = |c_lead| * ‖qℂ.roots.prod‖ := by
        rw [hroots_prod, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
      have hqℂ_c0 : ‖qℂ.coeff 0‖ = |q_const_ray.eval ε| := by
        have hq0_eq : q_const_ray.eval ε = qy.eval 0 := by
          rw [hq_const_eval ε]
          have h0 : Fin.cons (0 : ℝ) (ε • y₁) = (0 : ℝ) • b + Fin.cons 0 y' := by
            simp [y']
          rw [h0, ← hΦ_eval Q₀ 0 y', MvPolynomial.eval_eq_eval_mv_eval' y' 0 (Φ Q₀)]
        rw [hq0_eq]
        simp [qℂ, Polynomial.coeff_zero_eq_eval_zero, Polynomial.aeval_def]
      have hc_pos : 0 < |c_lead| := abs_pos.mpr hb_lead_ne0
      have hmul_le : |c_lead| * R_w ^ d ≤ |q_const_ray.eval ε| := by
        rw [← hqℂ_c0, hnorm_c0]
        exact mul_le_mul_of_nonneg_left hprod_ge hc_pos.le
      have hdiv_ge : R_w ^ d ≤ |q_const_ray.eval ε| / |c_lead| := (le_div_iff₀' hc_pos).mpr hmul_le
      linarith
    obtain ⟨w₀, hw₀_mem, hw₀_lt⟩ := hex_root
    have hqℂ_ne0 : qℂ ≠ 0 := by
      intro h0
      have h1 := congrArg Polynomial.leadingCoeff h0
      rw [hqℂ_lead, Polynomial.leadingCoeff_zero, Complex.ofReal_eq_zero] at h1
      exact hb_lead_ne0 h1
    have hw₀_root_q : Polynomial.aeval w₀ qy = 0 := by
      have hr := (Polynomial.mem_roots hqℂ_ne0).mp hw₀_mem
      simpa [qℂ, Polynomial.eval_map_algebraMap] using hr
    let v_y' : Fin (m + 1) → ℝ := Fin.cons 0 y'
    have hvy'_orth : v_y' ∈ nonnegOrthant (m + 1) :=
      Fin.cases le_rfl (fun i ↦ (hy'_pos i).le)
    have hb_orth : b ∈ nonnegOrthant (m + 1) := fun j ↦ (hb_pos j).le
    let F_line : ℂ → ℂ := fun w ↦ ∫ x : Fin (m + 1) → ℝ,
      Complex.exp (-∑ j : Fin (m + 1), (w * (b j : ℂ) + (v_y' j : ℂ)) * (x j : ℂ)) ∂μ
    have hF_an : AnalyticOnNhd ℂ F_line (Metric.ball (0 : ℂ) R_w) :=
      analyticOnNhd_complex_laplace_line hμ.1 hθ hint b v_y' hb_orth hvy'_orth
    let G_line : ℂ → ℂ := fun w ↦ F_line w * Polynomial.aeval w qy - Polynomial.aeval w py
    have hpoly_diff : ∀ S : Polynomial ℝ, Differentiable ℂ (fun w : ℂ ↦ Polynomial.aeval w S) := by
      intro S
      induction S using Polynomial.induction_on' with
      | add p q ihp ihq => simp only [map_add]; exact ihp.add ihq
      | monomial k r =>
        simp only [Polynomial.aeval_monomial]
        exact (differentiable_const _).mul (differentiable_id.pow k)
    have hG_an : AnalyticOnNhd ℂ G_line (Metric.ball (0 : ℂ) R_w) :=
      (hF_an.mul ((hpoly_diff qy).differentiableOn.analyticOnNhd Metric.isOpen_ball)).sub
        ((hpoly_diff py).differentiableOn.analyticOnNhd Metric.isOpen_ball)
    have hG_real : ∀ u : ℝ, 0 ≤ u → G_line (u : ℂ) = 0 := by
      intro u hu
      let s_u : Fin (m + 1) → ℝ := u • b + v_y'
      have hsu_orth : s_u ∈ nonnegOrthant (m + 1) :=
        add_mem_nonnegOrthant (smul_mem_nonnegOrthant hu hb_orth) hvy'_orth
      have hF_u : F_line (u : ℂ) = ((jointLaplace μ s_u : ℝ) : ℂ) := by
        rw [jointLaplace_def]
        have hint_u := hμ.1.integrable_exp_neg_dotProduct hsu_orth
        have hfun :
            (fun x : Fin (m + 1) → ℝ ↦
              Complex.exp (-∑ j : Fin (m + 1), ((u : ℂ) * (b j : ℂ) + (v_y' j : ℂ)) * (x j : ℂ))) =
              fun x : Fin (m + 1) → ℝ ↦ Complex.ofRealCLM (Real.exp (-(s_u ⬝ᵥ x))) := by
          funext x
          have hexp_eq :
              (-∑ j : Fin (m + 1), ((u : ℂ) * (b j : ℂ) + (v_y' j : ℂ)) * (x j : ℂ)) =
                ((-(s_u ⬝ᵥ x) : ℝ) : ℂ) := by
            simp [s_u, dotProduct, Complex.ofReal_sum]
          rw [hexp_eq, ← Complex.ofReal_exp]
          rfl
        dsimp only [F_line]
        rw [hfun, Complex.ofRealCLM.integral_comp_comm hint_u]
        rfl
      have hqy_u : Polynomial.aeval (u : ℂ) qy = ((MvPolynomial.eval s_u Q₀ : ℝ) : ℂ) := by
        rw [show (u : ℂ) = algebraMap ℝ ℂ u from rfl, Polynomial.aeval_algebraMap_apply]
        refine congrArg (algebraMap ℝ ℂ) ?_
        dsimp only [qy, q_poly, ev_y', ψ]
        change Polynomial.eval u _ = _
        rw [← MvPolynomial.eval_eq_eval_mv_eval' y' u (Φ Q₀), hΦ_eval]
        rfl
      have hpy_u : Polynomial.aeval (u : ℂ) py = ((MvPolynomial.eval s_u P₀ : ℝ) : ℂ) := by
        rw [show (u : ℂ) = algebraMap ℝ ℂ u from rfl, Polynomial.aeval_algebraMap_apply]
        refine congrArg (algebraMap ℝ ℂ) ?_
        dsimp only [py, p_poly, ev_y', ψ]
        change Polynomial.eval u _ = _
        rw [← MvPolynomial.eval_eq_eval_mv_eval' y' u (Φ P₀), hΦ_eval]
        rfl
      dsimp only [G_line]
      rw [hF_u, hqy_u, hpy_u, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.ofReal_eq_zero, hglobal_red s_u hsu_orth, sub_self]
    let c₀ : ℂ := ((R_w / 2 : ℝ) : ℂ)
    have hc₀_mem : c₀ ∈ Metric.ball (0 : ℂ) R_w := by
      simp only [c₀, Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ R_w / 2)]
      linarith
    have hfreq : ∃ᶠ z in 𝓝[≠] c₀, G_line z = 0 := by
      let seq : ℕ → ℂ := fun k ↦ ((R_w / 2 + R_w / (4 * ((k : ℝ) + 1)) : ℝ) : ℂ)
      have htend : Tendsto seq atTop (𝓝[≠] c₀) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun k hEq ↦ ?_⟩
        · have h0 :
              Tendsto (fun k : ℕ ↦ R_w / 2 + R_w / (4 * ((k : ℝ) + 1))) atTop (𝓝 (R_w / 2)) := by
            have hinv : Tendsto (fun k : ℕ ↦ R_w / (4 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
              have h1 : Tendsto (fun k : ℕ ↦ (4 * ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by norm_num)
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              simpa [div_eq_mul_inv] using h1.const_mul R_w
            simpa using tendsto_const_nhds.add hinv
          exact (Complex.continuous_ofReal.tendsto (R_w / 2)).comp h0
        · have hre := congrArg Complex.re hEq
          simp only [seq, c₀, Complex.ofReal_re] at hre
          have hpos : 0 < R_w / (4 * ((k : ℝ) + 1)) := by positivity
          linarith
      exact htend.frequently (Eventually.of_forall fun k ↦ hG_real _ (by positivity)).frequently
    have hG_ball : EqOn G_line 0 (Metric.ball (0 : ℂ) R_w) :=
      hG_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        (convex_ball (0 : ℂ) R_w).isPreconnected hc₀_mem hfreq
    have hw₀_mem_ball : w₀ ∈ Metric.ball (0 : ℂ) R_w := by
      simpa [Metric.mem_ball, dist_zero_right] using hw₀_lt
    have hGw₀ := hG_ball hw₀_mem_ball
    simp only [G_line, Pi.zero_apply, hw₀_root_q, mul_zero, zero_sub, neg_eq_zero] at hGw₀
    have hbez_y' := congrArg (Polynomial.map ev_y') hbezout
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at hbez_y'
    have hbez_w₀ := congrArg (Polynomial.aeval w₀) hbez_y'
    rw [map_add, map_mul, map_mul, hw₀_root_q, hGw₀, zero_mul, zero_mul, add_zero,
      Polynomial.aeval_C] at hbez_w₀
    exact hRes_ε (Complex.ofReal_eq_zero.mp hbez_w₀.symm)
  have hdeg_le : P₀.totalDegree ≤ Q₀.totalDegree := by
    by_contra hdeg_gt
    have hdeg_lt : Q₀.totalDegree < P₀.totalDegree := Nat.lt_of_not_ge hdeg_gt
    have hP₀_ne0 : P₀ ≠ 0 := by
      intro h0
      rw [h0, MvPolynomial.totalDegree_zero] at hdeg_lt
      omega
    have hlead_prod_ne0 :
        leadingHomogeneousPart Q₀ * leadingHomogeneousPart P₀ ≠ 0 :=
      mul_ne_zero ((leadingHomogeneousPart_eq_zero_iff Q₀).not.mpr hQ₀_ne0)
        ((leadingHomogeneousPart_eq_zero_iff P₀).not.mpr hP₀_ne0)
    obtain ⟨a, ha_pos, ha_leads⟩ :=
      exists_eval_ne_zero_of_isOpen_nonempty hlead_prod_ne0 hU_open ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
    rw [map_mul] at ha_leads
    have ha_Q : MvPolynomial.eval a (leadingHomogeneousPart Q₀) ≠ 0 := left_ne_zero_of_mul ha_leads
    have ha_P : MvPolynomial.eval a (leadingHomogeneousPart P₀) ≠ 0 := right_ne_zero_of_mul ha_leads
    let uQ : Polynomial ℝ := ∑ k ∈ Finset.range (Q₀.totalDegree + 1),
      Polynomial.monomial k (MvPolynomial.eval a (MvPolynomial.homogeneousComponent k Q₀))
    let uP : Polynomial ℝ := ∑ k ∈ Finset.range (P₀.totalDegree + 1),
      Polynomial.monomial k (MvPolynomial.eval a (MvPolynomial.homogeneousComponent k P₀))
    have huQ_eval : ∀ t : ℝ, uQ.eval t = MvPolynomial.eval (t • a) Q₀ := by
      intro t
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent Q₀]
      dsimp only [uQ]
      rw [map_sum]
      change (Polynomial.evalRingHom t) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(MvPolynomial.homogeneousComponent_isHomogeneous k Q₀).eval_smul,
        Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]
    have huP_eval : ∀ t : ℝ, uP.eval t = MvPolynomial.eval (t • a) P₀ := by
      intro t
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P₀]
      dsimp only [uP]
      rw [map_sum]
      change (Polynomial.evalRingHom t) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(MvPolynomial.homogeneousComponent_isHomogeneous k P₀).eval_smul,
        Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]
    have huQ_deg : uQ.natDegree = Q₀.totalDegree := by
      refine le_antisymm ?_ ?_
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        dsimp only [uQ]
        change (Polynomial.lcoeff ℝ k) _ = 0
        rw [map_sum, Finset.sum_eq_zero]
        intro j hj
        have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
        simp [Polynomial.coeff_monomial, hjk]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        dsimp only [uQ]
        change (Polynomial.lcoeff ℝ Q₀.totalDegree) _ ≠ 0
        rw [map_sum, Finset.sum_eq_single Q₀.totalDegree]
        · simpa [leadingHomogeneousPart_def] using ha_Q
        · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    have huP_deg : uP.natDegree = P₀.totalDegree := by
      refine le_antisymm ?_ ?_
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        dsimp only [uP]
        change (Polynomial.lcoeff ℝ k) _ = 0
        rw [map_sum, Finset.sum_eq_zero]
        intro j hj
        have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
        simp [Polynomial.coeff_monomial, hjk]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        dsimp only [uP]
        change (Polynomial.lcoeff ℝ P₀.totalDegree) _ ≠ 0
        rw [map_sum, Finset.sum_eq_single P₀.totalDegree]
        · simpa [leadingHomogeneousPart_def] using ha_P
        · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    have huQ_ne0 : uQ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff Q₀.totalDegree) h0
      dsimp only [uQ] at h1
      change (Polynomial.lcoeff ℝ Q₀.totalDegree) _ = 0 at h1
      rw [map_sum, Finset.sum_eq_single Q₀.totalDegree] at h1
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same] at h1
        exact ha_Q h1
      · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    have huP_ne0 : uP ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff P₀.totalDegree) h0
      dsimp only [uP] at h1
      change (Polynomial.lcoeff ℝ P₀.totalDegree) _ = 0 at h1
      rw [map_sum, Finset.sum_eq_single P₀.totalDegree] at h1
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same] at h1
        exact ha_P h1
      · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    let dP : ℕ := P₀.totalDegree
    have hdP_pos : 1 ≤ dP := by
      dsimp only [dP]
      omega
    let cP : ℝ := |uP.coeff dP|
    have hcP_pos : 0 < cP := abs_pos.mpr (by
      dsimp only [dP]
      rw [← huP_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr huP_ne0)
    let BQ : ℝ := ∑ k ∈ Finset.range dP, |uQ.coeff k|
    let BP : ℝ := ∑ k ∈ Finset.range dP, |uP.coeff k|
    have hBQ_nn : 0 ≤ BQ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hBP_nn : 0 ≤ BP := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let t : ℝ := max 1 ((2 * BQ + BP + 1) / cP)
    have ht_ge1 : 1 ≤ t := le_max_left 1 _
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
    have huQ_bound : |uQ.eval t| ≤ BQ * t ^ (dP - 1) := by
      have hdegQ_lt : uQ.natDegree < dP := by rw [huQ_deg]; exact hdeg_lt
      rw [Polynomial.eval_eq_sum_range' hdegQ_lt]
      calc |∑ k ∈ Finset.range dP, uQ.coeff k * t ^ k|
          ≤ ∑ k ∈ Finset.range dP, |uQ.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range dP, |uQ.coeff k| * t ^ (dP - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ dP - 1 := by have := Finset.mem_range.mp hk; omega
          rw [abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le k)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht_ge1 hk_le) (abs_nonneg _)
        _ = BQ * t ^ (dP - 1) := by rw [← Finset.sum_mul]
    have huP_lower : (2 * BQ + 1) * t ^ (dP - 1) ≤ |uP.eval t| := by
      have hdegP_eq : uP.natDegree = dP := huP_deg
      rw [Polynomial.eval_eq_sum_range, hdegP_eq, Finset.sum_range_succ]
      have hrest_bound : |∑ k ∈ Finset.range dP, uP.coeff k * t ^ k| ≤ BP * t ^ (dP - 1) := by
        calc |∑ k ∈ Finset.range dP, uP.coeff k * t ^ k|
            ≤ ∑ k ∈ Finset.range dP, |uP.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range dP, |uP.coeff k| * t ^ (dP - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ dP - 1 := by have := Finset.mem_range.mp hk; omega
            rw [abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le k)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht_ge1 hk_le) (abs_nonneg _)
          _ = BP * t ^ (dP - 1) := by rw [← Finset.sum_mul]
      have hlead_abs : |uP.coeff dP * t ^ dP| = (cP * t) * t ^ (dP - 1) := by
        have hdP_split : dP = 1 + (dP - 1) := by omega
        have ht_pow : t ^ dP = t * t ^ (dP - 1) := by
          conv_lhs => rw [hdP_split, pow_add, pow_one]
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le dP), ht_pow]
        dsimp only [cP]
        ring
      have hcPt : 2 * BQ + BP + 1 ≤ cP * t := by
        have h1 : (2 * BQ + BP + 1) / cP ≤ t := le_max_right 1 _
        have h2 := (div_le_iff₀ hcP_pos).mp h1
        linarith
      have hpow_pos : 0 < t ^ (dP - 1) := pow_pos ht_pos _
      have htri : |uP.coeff dP * t ^ dP| - |∑ k ∈ Finset.range dP, uP.coeff k * t ^ k| ≤
          |∑ k ∈ Finset.range dP, uP.coeff k * t ^ k + uP.coeff dP * t ^ dP| := by
        rw [add_comm]
        exact abs_sub_abs_le_abs_add _ _
      nlinarith
    have huP_pos_abs : 1 ≤ |uP.eval t| := by
      have hpow1 : 1 ≤ t ^ (dP - 1) := one_le_pow₀ ht_ge1
      nlinarith
    have h2_mul_le : 2 * |uQ.eval t| < |uP.eval t| := by
      have hpow_pos : 0 < t ^ (dP - 1) := pow_pos ht_pos _
      nlinarith
    have huQ_t_ne0 : uQ.eval t ≠ 0 := by
      intro h0
      have hta_orth : t • a ∈ nonnegOrthant n :=
        smul_mem_nonnegOrthant ht_pos.le fun j ↦ (ha_pos j).le
      have hrel_t := hglobal_red (t • a) hta_orth
      rw [← huQ_eval t, ← huP_eval t, h0, mul_zero] at hrel_t
      have hP0 : |uP.eval t| = 0 := by rw [← hrel_t, abs_zero]
      linarith
    have h2_le : 2 ≤ |uP.eval t / uQ.eval t| := by
      rw [abs_div, le_div_iff₀ (abs_pos.mpr huQ_t_ne0)]
      linarith
    have hta_orth : t • a ∈ nonnegOrthant n :=
      smul_mem_nonnegOrthant ht_pos.le fun j ↦ (ha_pos j).le
    have hrel_t := hglobal_red (t • a) hta_orth
    rw [← huQ_eval t, ← huP_eval t] at hrel_t
    have hL_eq : jointLaplace μ (t • a) = uP.eval t / uQ.eval t :=
      eq_div_of_mul_eq huQ_t_ne0 hrel_t
    have hL_le1 := hμ.1.jointLaplace_le_one hta_orth
    have hL_nn := jointLaplace_nonneg μ (t • a)
    rw [← hL_eq, abs_of_nonneg hL_nn] at h2_le
    linarith
  exact ⟨hμ.1, P₀, Q₀, hQ₀_zero_ne, hdeg_le, fun s hs hQs ↦
    eq_div_of_mul_eq hQs (hglobal_red s hs)⟩

/-- **Bladt--Nielsen rationality characterization (`\label{def-bn}`, forward direction)**:
every multivariate matrix-exponential distribution `μ ∈ MVME_n` has a proper rational joint Laplace
transform (`IsRationalJointLaplace μ`). -/
theorem IsMVME.isRationalJointLaplace {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsMVME μ) :
    IsRationalJointLaplace μ :=
  isRationalJointLaplace_of_isMVME hμ

/-- **Bladt--Nielsen equivalence (`\label{def-bn}`)**:
a probability measure supported on `nonnegOrthant n` has all nonzero nonnegative linear projections
univariate matrix-exponential (`IsMVME μ`) if and only if its joint Laplace transform is proper
rational (`IsRationalJointLaplace μ`). -/
theorem isMVME_iff_isRationalJointLaplace {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsMVME μ ↔ IsRationalJointLaplace μ :=
  ⟨IsMVME.isRationalJointLaplace, IsRationalJointLaplace.isMVME⟩

end Papers.arxiv_2605_15395
