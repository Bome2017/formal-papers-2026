module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Jihun Hwang, Hemanta K.
   Maji, Ilya D. Shkredov, Xiuyu Ye, "Energy Estimation of the Hamming Slice and its
   Applications", arXiv:2609.08056 (v1), https://arxiv.org/abs/2609.08056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2609_08056.CarryAutomaton
public import Papers.arxiv_2609_08056.LowerBound
public import Papers.arxiv_2609_08056.SpectralGap
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Section 6 Energy Estimate and Two-Sided Optimal Asymptotics

Formalizes Section 6 (`energy.tex`, lines 1--166) and the two-sided statements of Theorems 3 and 4
(`intro.tex`, lines 122--145) for `arXiv:2609.08056v1`, proved under standard Lean axioms.

## Main declarations

* `torusCube_measurableSet`, `closeRegion_measurableSet`, `farRegion_measurableSet`,
  `volume_torusCube`.
* `coeff_mvPolynomial_eq_torusIntegral`, `coeff_energyDiffPoly_eq_torusIntegral`,
  `abs_coeff_energyDiffPoly_le_torusIntegral`, `integrableOn_norm_energyDiffTorus`,
  `integral_norm_energyDiffTorus_eq_add`.
* `integral_close_estimate` (`\label{clm:int-close}`), `integral_far_estimate`
  (`\label{clm:int-far}`).
* `excess_addEnergy_upper`, `nonzero_fourth_moment_upper` (`\label{thm:energy}`),
  `excess_addEnergy_optimal_asymp`, `nonzero_fourth_moment_optimal_asymp` (`\label{thm:lower}`).

## Source correspondence

* `energy.tex` (`\label{sec:energy}`, `\label{eq:target-1}`,
  `\label{clm:int-close}`, `\label{clm:int-far}`, `\label{sec:int-close}`, `\label{sec:int-far}`):
  torus orthogonality (lines 36--45), close-region integral (lines 58--63, 76--123), and
  far-region integral (lines 65--70, 126--166).
* `intro.tex` (`\label{thm:energy}`, `\label{thm:lower}`,
  lines 122--145): uniform fourth-moment and excess-energy upper bounds and two-sided optimal
  asymptotics at `optimalWeight n`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08056

open MeasureTheory

/-! ### 1. Four-torus measurability, volume, and Cauchy/Fourier orthogonality -/

private lemma torusCube_eq_univ_pi :
    torusCube = Set.univ.pi (fun _ : Fin 4 ↦ Set.Icc (-Real.pi) Real.pi) := by
  ext θ; simp only [mem_torusCube_iff, Set.mem_univ_pi, Set.mem_Icc]

private lemma isCompact_torusCube : IsCompact torusCube := by
  rw [torusCube_eq_univ_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The four-torus fundamental cube `[-\pi, \pi]^4` is measurable. -/
theorem torusCube_measurableSet : MeasurableSet torusCube := by
  rw [torusCube_eq_univ_pi]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The close region `\Theta_{\mathrm{close}}(\tau)` is measurable for every `\tau : ℝ`. -/
theorem closeRegion_measurableSet (τ : ℝ) : MeasurableSet (closeRegion τ) := by
  have heq : closeRegion τ = torusCube ∩ Set.univ.pi (fun _ : Fin 4 ↦ Set.Icc (-τ) τ) := by
    ext θ; simp only [mem_closeRegion_iff, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  rw [heq]
  exact torusCube_measurableSet.inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

/-- The far region `\Theta_{\mathrm{far}}(\tau)` is measurable for every `\tau : ℝ`. -/
theorem farRegion_measurableSet (τ : ℝ) : MeasurableSet (farRegion τ) := by
  rw [farRegion_def]
  exact torusCube_measurableSet.diff (closeRegion_measurableSet τ)

/-- Lebesgue volume of the four-torus fundamental cube: `\mathrm{vol}([-\pi, \pi]^4) = (2\pi)^4`. -/
theorem volume_torusCube : volume torusCube = ENNReal.ofReal ((2 * Real.pi) ^ 4) := by
  rw [torusCube_eq_univ_pi, volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) 4).symm

private lemma continuous_torusPoint : Continuous torusPoint := by
  rw [show torusPoint = fun θ j ↦ Complex.exp (Complex.I * (θ j : ℂ)) from
    funext torusPoint_def]
  exact continuous_pi fun j ↦
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_apply j)))

private lemma continuous_finset_sum_local {ι X M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have h2 : Continuous (fun x ↦ ∑ j ∈ s, f j x) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact h1.add h2

private lemma integrable_finset_sum_local {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have h2 : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact h1.add h2

private lemma integral_finset_sum_local {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have h2 : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ :=
      integrable_finset_sum_local s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_aeval_mvPolynomial (P : MvPolynomial (Fin 4) ℝ) :
    Continuous (fun u : Fin 4 → ℂ ↦ MvPolynomial.aeval u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (continuous_apply j)

private lemma continuous_torusPhase (w : ℕ) :
    Continuous (fun θ : Fin 4 → ℝ ↦
      Complex.exp (-Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ))) := by
  refine Complex.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finset_sum_local Finset.univ fun j _ ↦
    Complex.continuous_ofReal.comp (continuous_apply j)

private lemma exp_nat_mul_two_pi_mul_I (m : ℕ) :
    Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  have h2pi : Complex.exp (2 * Real.pi * Complex.I) = 1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I = Real.pi * Complex.I + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    norm_num
  induction m with
  | zero => simp
  | succ m ih => push_cast; rw [add_mul, one_mul, Complex.exp_add, ih, h2pi, mul_one]

private lemma exp_int_mul_two_pi_mul_I (k : ℤ) :
    Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · push_cast; exact exp_nat_mul_two_pi_mul_I m
  · push_cast; rw [neg_mul, Complex.exp_neg, exp_nat_mul_two_pi_mul_I m, inv_one]

private lemma integral_Icc_neg_pi_pi_exp_int (k : ℤ) :
    (∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, ↓reduceIte]
    push_cast; ring
  · simp only [hk, ↓reduceIte]
    let c : ℂ := (k : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [show (fun t : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) from rfl,
      integral_exp_mul_complex hc]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
          dsimp [c]; push_cast; ring,
        Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

private lemma integrableOn_monomial_mul_phase (d : Fin 4 →₀ ℕ) (c : ℝ) (w : ℕ) :
    IntegrableOn (fun θ ↦ MvPolynomial.aeval (torusPoint θ) (MvPolynomial.monomial d c) *
      Complex.exp (-Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ))) torusCube := by
  have hcont : Continuous (fun θ : Fin 4 → ℝ ↦
      MvPolynomial.aeval (torusPoint θ) (MvPolynomial.monomial d c) *
        Complex.exp (-Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ))) :=
    ((continuous_aeval_mvPolynomial _).comp continuous_torusPoint).mul (continuous_torusPhase w)
  exact hcont.continuousOn.integrableOn_compact isCompact_torusCube

private lemma integral_torusCube_monomial_mul_phase (d : Fin 4 →₀ ℕ) (c : ℝ) (w : ℕ) :
    (∫ θ in torusCube,
      MvPolynomial.aeval (torusPoint θ) (MvPolynomial.monomial d c) *
        Complex.exp (-Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ))) =
      if d = diagMonomial w then (c : ℂ) * (2 * Real.pi : ℂ) ^ 4 else 0 := by
  have hintegrand : ∀ θ : Fin 4 → ℝ,
      MvPolynomial.aeval (torusPoint θ) (MvPolynomial.monomial d c) *
          Complex.exp (-Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ)) =
        (c : ℂ) * ∏ j : Fin 4, Complex.exp (((d j : ℂ) - (w : ℂ)) * Complex.I * (θ j : ℂ)) :=
    fun θ ↦ by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
        (fun j _ ↦ pow_zero _)]
      have hprod1 : (∏ j : Fin 4, torusPoint θ j ^ d j) =
          ∏ j : Fin 4, Complex.exp ((d j : ℂ) * Complex.I * (θ j : ℂ)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [torusPoint_apply, ← Complex.exp_nat_mul]
        congr 1; ring
      have hprod2 : Complex.exp (-Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ)) =
          ∏ j : Fin 4, Complex.exp (-Complex.I * (w : ℂ) * (θ j : ℂ)) := by
        rw [Finset.mul_sum, Complex.exp_sum]
      rw [hprod1, hprod2, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1; ring
  simp_rw [hintegrand]
  rw [integral_const_mul]
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)
  have hfin : IsFiniteMeasure μ₀ := ⟨by
    dsimp [μ₀]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hmeas :
      (volume : Measure (Fin 4 → ℝ)).restrict torusCube = Measure.pi (fun _ : Fin 4 ↦ μ₀) := by
    rw [torusCube_eq_univ_pi, volume_pi, Measure.restrict_pi_pi]
  have h1d (j : Fin 4) :
      (∫ t : ℝ, Complex.exp (((d j : ℂ) - (w : ℂ)) * Complex.I * (t : ℂ)) ∂μ₀) =
        if (d j : ℤ) - (w : ℤ) = 0 then (2 * Real.pi : ℂ) else 0 := by
    simpa [μ₀, Int.cast_sub] using integral_Icc_neg_pi_pi_exp_int ((d j : ℤ) - (w : ℤ))
  rw [hmeas, integral_fintype_prod_eq_prod (fun (j : Fin 4) (t : ℝ) ↦
    Complex.exp (((d j : ℂ) - (w : ℂ)) * Complex.I * (t : ℂ)))]
  simp_rw [h1d]
  by_cases hd : d = diagMonomial w
  · subst hd
    simp only [diagMonomial_apply, sub_self, ↓reduceIte, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · have hex : ∃ j₀ : Fin 4, d j₀ ≠ w := by
      by_contra hall
      push Not at hall
      exact hd (DFunLike.ext d (diagMonomial w) fun j ↦ by rw [diagMonomial_apply]; exact hall j)
    rcases hex with ⟨j₀, hj₀⟩
    have hzero : (∏ j : Fin 4, if (d j : ℤ) - (w : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [sub_eq_zero, hj₀])
    simp only [hd, ↓reduceIte, hzero, mul_zero]

/-- Fourier orthogonality coefficient extraction on the four-torus for any `P ∈ ℝ[X₀, X₁, X₂, X₃]`
(`energy.tex`, lines 36--41). -/
theorem coeff_mvPolynomial_eq_torusIntegral (P : MvPolynomial (Fin 4) ℝ) (w : ℕ) :
    ((P.coeff (diagMonomial w) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) ^ (-4 : ℤ) *
        ∫ θ in torusCube,
          MvPolynomial.aeval (torusPoint θ) P *
            Complex.exp (-Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ)) := by
  have hsum_int :
      (∫ θ in torusCube,
          MvPolynomial.aeval (torusPoint θ) P *
            Complex.exp (-Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ))) =
        ∑ d ∈ P.support, ∫ θ in torusCube,
          MvPolynomial.aeval (torusPoint θ) (MvPolynomial.monomial d (P.coeff d)) *
            Complex.exp (-Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    simp_rw [map_sum, Finset.sum_mul]
    exact integral_finset_sum_local P.support
      fun d _ ↦ integrableOn_monomial_mul_phase d (P.coeff d) w
  rw [hsum_int]
  simp_rw [integral_torusCube_monomial_mul_phase, Finset.sum_ite_eq']
  have hcoeff :
      (if diagMonomial w ∈ P.support then
          ((P.coeff (diagMonomial w) : ℝ) : ℂ) * (2 * Real.pi : ℂ) ^ 4
        else 0) =
        ((P.coeff (diagMonomial w) : ℝ) : ℂ) * (2 * Real.pi : ℂ) ^ 4 := by
    split_ifs with hmem
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hmem, Complex.ofReal_zero, zero_mul]
  rw [hcoeff]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [zpow_neg]
  field_simp [h2pi]

/-- Four-torus Fourier representation of the diagonal coefficient `[u^w] G(u)` (`energy.tex`
lines 36--41). -/
theorem coeff_energyDiffPoly_eq_torusIntegral (n w : ℕ) :
    (((energyDiffPoly n).coeff (diagMonomial w) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) ^ (-4 : ℤ) *
        ∫ θ in torusCube,
          energyDiffTorus n θ *
            Complex.exp (-Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ)) := by
  simpa only [aeval_torusPoint_energyDiffPoly] using
    coeff_mvPolynomial_eq_torusIntegral (energyDiffPoly n) w

private lemma continuous_energyDiffTorus (n : ℕ) : Continuous (energyDiffTorus n) := by
  rw [show energyDiffTorus n = fun θ ↦ MvPolynomial.aeval (torusPoint θ) (energyDiffPoly n) from
    funext fun θ ↦ (aeval_torusPoint_energyDiffPoly n θ).symm]
  exact (continuous_aeval_mvPolynomial (energyDiffPoly n)).comp continuous_torusPoint

/-- Triangle-inequality bound `|[u^w] G(u)| ≤ (2π)^{-4} ∫_{[-π,π]^4} ‖G(θ)‖ dθ` (`energy.tex`
lines 42--45). -/
theorem abs_coeff_energyDiffPoly_le_torusIntegral (n w : ℕ) :
    |(energyDiffPoly n).coeff (diagMonomial w)| ≤
      (2 * Real.pi) ^ (-4 : ℝ) * ∫ θ in torusCube, ‖energyDiffTorus n θ‖ := by
  have h1 : |(energyDiffPoly n).coeff (diagMonomial w)| =
      ‖(((energyDiffPoly n).coeff (diagMonomial w) : ℝ) : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [h1, coeff_energyDiffPoly_eq_torusIntegral n w, norm_mul, norm_zpow, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    ← Real.rpow_intCast (2 * Real.pi) (-4), show ((-4 : ℤ) : ℝ) = (-4 : ℝ) by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards with θ
  rw [norm_mul, show -Complex.I * (w : ℂ) * ∑ j : Fin 4, (θ j : ℂ) =
      ((-(w : ℝ) * ∑ j : Fin 4, θ j : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Integrability of `θ ↦ ‖energyDiffTorus n θ‖` on `[-\pi, \pi]^4`. -/
theorem integrableOn_norm_energyDiffTorus (n : ℕ) :
    IntegrableOn (fun θ ↦ ‖energyDiffTorus n θ‖) torusCube :=
  (continuous_energyDiffTorus n).norm.continuousOn.integrableOn_compact isCompact_torusCube

/-- Decomposition of `∫_{[-π,π]^4} ‖G(θ)‖` over `closeRegion τ` and `farRegion τ`. -/
theorem integral_norm_energyDiffTorus_eq_add (n : ℕ) (τ : ℝ) :
    ∫ θ in torusCube, ‖energyDiffTorus n θ‖ =
      (∫ θ in closeRegion τ, ‖energyDiffTorus n θ‖) +
        (∫ θ in farRegion τ, ‖energyDiffTorus n θ‖) := by
  rw [← closeRegion_union_farRegion τ]
  exact setIntegral_union (disjoint_closeRegion_farRegion τ) (farRegion_measurableSet τ)
    ((integrableOn_norm_energyDiffTorus n).mono_set (closeRegion_subset_torusCube τ))
    ((integrableOn_norm_energyDiffTorus n).mono_set (farRegion_subset_torusCube τ))

/-! ### 2. Close-region Gaussian integral bound (`\label{clm:int-close}`) -/

private lemma real_pow_four_mul_exp_le {b : ℝ} (hb : 0 < b) (t : ℝ) :
    t ^ 4 * Real.exp (-b * t ^ 2) ≤ (16 / b ^ 2) * Real.exp (-(b / 2) * t ^ 2) := by
  let x : ℝ := (b / 4) * t ^ 2
  have hx0 : 0 ≤ x := by positivity
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : x ^ 2 ≤ (Real.exp x) ^ 2 := pow_le_pow_left₀ hx0 h1 2
  have hexp : (Real.exp x) ^ 2 = Real.exp ((b / 2) * t ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; dsimp [x]; ring
  have hxsq : x ^ 2 = (b ^ 2 / 16) * t ^ 4 := by dsimp [x]; ring
  rw [hexp, hxsq] at h2
  have hmul := mul_le_mul_of_nonneg_right h2 (mul_nonneg (show 0 ≤ 16 / b ^ 2 by positivity)
    (Real.exp_pos (-b * t ^ 2)).le)
  have hlhs : (b ^ 2 / 16) * t ^ 4 * ((16 / b ^ 2) * Real.exp (-b * t ^ 2)) =
      t ^ 4 * Real.exp (-b * t ^ 2) := by
    field_simp [hb.ne']
  have hrhs : Real.exp ((b / 2) * t ^ 2) * ((16 / b ^ 2) * Real.exp (-b * t ^ 2)) =
      (16 / b ^ 2) * Real.exp (-(b / 2) * t ^ 2) := by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma integrable_pow_four_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ t ^ 4 * Real.exp (-b * t ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul (16 / b ^ 2)).mono' ?_ ?_
  · exact ((continuous_pow 4).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact real_pow_four_mul_exp_le hb t

private lemma integral_pow_four_mul_exp_le {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, t ^ 4 * Real.exp (-b * t ^ 2) ≤ (16 / b ^ 2) * Real.sqrt (2 * Real.pi / b) := by
  refine (integral_mono (integrable_pow_four_mul_exp hb)
    ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul (16 / b ^ 2))
    (real_pow_four_mul_exp_le hb)).trans_eq ?_
  rw [integral_const_mul, integral_gaussian (b / 2), div_div_eq_mul_div, mul_comm Real.pi 2]

private lemma thetaNormSq_sq_le (θ : Fin 4 → ℝ) :
    thetaNormSq θ ^ 2 ≤ 4 * ∑ j : Fin 4, (θ j) ^ 4 := by
  rw [thetaNormSq_apply]
  refine (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
    (f := fun j ↦ (θ j) ^ 2)).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_thetaNormSq_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable (fun θ : Fin 4 → ℝ ↦ thetaNormSq θ ^ 2 * Real.exp (-b * thetaNormSq θ)) := by
  let g : Fin 4 → Fin 4 → ℝ → ℝ := fun j k t ↦
    if k = j then t ^ 4 * Real.exp (-b * t ^ 2) else Real.exp (-b * t ^ 2)
  have hg_int : ∀ j k : Fin 4, Integrable (g j k) := fun j k ↦ by
    dsimp [g]; split_ifs
    · exact integrable_pow_four_mul_exp hb
    · exact integrable_exp_neg_mul_sq hb
  have hprod_eq : ∀ j : Fin 4, ∀ θ : Fin 4 → ℝ,
      (∏ k : Fin 4, g j k (θ k)) = (θ j) ^ 4 * Real.exp (-b * thetaNormSq θ) := fun j θ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g j k (θ k)) (Finset.mem_univ j)]
    have her : (∏ k ∈ Finset.univ.erase j, g j k (θ k)) =
        ∏ k ∈ Finset.univ.erase j, Real.exp (-b * (θ k) ^ 2) :=
      Finset.prod_congr rfl fun k hk ↦ by
        simp [g, (Finset.mem_erase.mp hk).1]
    rw [her, show g j j (θ j) = (θ j) ^ 4 * Real.exp (-b * (θ j) ^ 2) by simp [g],
      mul_assoc, Finset.mul_prod_erase Finset.univ (fun k ↦ Real.exp (-b * (θ k) ^ 2))
        (Finset.mem_univ j), ← Real.exp_sum, ← Finset.mul_sum, ← thetaNormSq_apply]
  have hgp : ∀ j : Fin 4, Integrable (fun θ : Fin 4 → ℝ ↦ ∏ k : Fin 4, g j k (θ k)) volume :=
    fun j ↦ by rw [volume_pi]; exact Integrable.fintype_prod (hg_int j)
  have hsum_int : Integrable (fun θ : Fin 4 → ℝ ↦
      4 * ∑ j : Fin 4, (θ j) ^ 4 * Real.exp (-b * thetaNormSq θ)) := by
    refine Integrable.const_mul (integrable_finset_sum_local Finset.univ fun j _ ↦ ?_) 4
    simpa only [hprod_eq j] using hgp j
  refine hsum_int.mono' ?_ ?_
  · have hcont : Continuous (fun θ : Fin 4 → ℝ ↦
        thetaNormSq θ ^ 2 * Real.exp (-b * thetaNormSq θ)) := by
      have ht : Continuous thetaNormSq := by
        rw [show thetaNormSq = fun θ ↦ ∑ j : Fin 4, (θ j) ^ 2 from funext thetaNormSq_apply]
        exact continuous_finset_sum_local Finset.univ fun j _ ↦ (continuous_apply j).pow 2
      exact (ht.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul ht))
    exact hcont.aestronglyMeasurable
  · filter_upwards with θ
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    calc thetaNormSq θ ^ 2 * Real.exp (-b * thetaNormSq θ)
        ≤ (4 * ∑ j : Fin 4, (θ j) ^ 4) * Real.exp (-b * thetaNormSq θ) :=
          mul_le_mul_of_nonneg_right (thetaNormSq_sq_le θ) (Real.exp_pos _).le
      _ = 4 * ∑ j : Fin 4, (θ j) ^ 4 * Real.exp (-b * thetaNormSq θ) := by
          rw [mul_assoc, Finset.sum_mul]

private lemma integral_thetaNormSq_sq_mul_exp_le {b : ℝ} (hb : 0 < b) :
    ∫ θ : Fin 4 → ℝ, thetaNormSq θ ^ 2 * Real.exp (-b * thetaNormSq θ) ≤
      (256 * Real.sqrt 2 * Real.pi ^ 2) / b ^ 4 := by
  let g : Fin 4 → Fin 4 → ℝ → ℝ := fun j k t ↦
    if k = j then t ^ 4 * Real.exp (-b * t ^ 2) else Real.exp (-b * t ^ 2)
  have hg_int : ∀ j k : Fin 4, Integrable (g j k) := fun j k ↦ by
    dsimp [g]; split_ifs
    · exact integrable_pow_four_mul_exp hb
    · exact integrable_exp_neg_mul_sq hb
  have hprod_eq : ∀ j : Fin 4, ∀ θ : Fin 4 → ℝ,
      (∏ k : Fin 4, g j k (θ k)) = (θ j) ^ 4 * Real.exp (-b * thetaNormSq θ) := fun j θ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g j k (θ k)) (Finset.mem_univ j)]
    have her : (∏ k ∈ Finset.univ.erase j, g j k (θ k)) =
        ∏ k ∈ Finset.univ.erase j, Real.exp (-b * (θ k) ^ 2) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [g, (Finset.mem_erase.mp hk).1]
    rw [her, show g j j (θ j) = (θ j) ^ 4 * Real.exp (-b * (θ j) ^ 2) by simp [g],
      mul_assoc, Finset.mul_prod_erase Finset.univ (fun k ↦ Real.exp (-b * (θ k) ^ 2))
        (Finset.mem_univ j), ← Real.exp_sum, ← Finset.mul_sum, ← thetaNormSq_apply]
  have hgp : ∀ j : Fin 4, Integrable (fun θ : Fin 4 → ℝ ↦ ∏ k : Fin 4, g j k (θ k)) volume :=
    fun j ↦ by rw [volume_pi]; exact Integrable.fintype_prod (hg_int j)
  have hsum_int : Integrable (fun θ : Fin 4 → ℝ ↦
      4 * ∑ j : Fin 4, ∏ k : Fin 4, g j k (θ k)) :=
    (integrable_finset_sum_local Finset.univ fun j _ ↦ hgp j).const_mul 4
  have hmono :
      (∫ θ : Fin 4 → ℝ, thetaNormSq θ ^ 2 * Real.exp (-b * thetaNormSq θ)) ≤
        ∫ θ : Fin 4 → ℝ, 4 * ∑ j : Fin 4, ∏ k : Fin 4, g j k (θ k) := by
    refine integral_mono (integrable_thetaNormSq_sq_mul_exp hb) hsum_int fun θ ↦ ?_
    simp_rw [hprod_eq, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (thetaNormSq_sq_le θ) (Real.exp_pos _).le
  have hfac : ∀ j : Fin 4,
      (∫ θ : Fin 4 → ℝ, ∏ k : Fin 4, g j k (θ k)) ≤
        (16 * Real.sqrt 2 * Real.pi ^ 2) / b ^ 4 := fun j ↦ by
    rw [integral_fintype_prod_volume_eq_prod (g j),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ t : ℝ, g j k t) (Finset.mem_univ j)]
    have her : (∏ k ∈ Finset.univ.erase j, ∫ t : ℝ, g j k t) =
        (Real.sqrt (Real.pi / b)) ^ 3 := by
      have hcon : ∀ k ∈ Finset.univ.erase j, (∫ t : ℝ, g j k t) = Real.sqrt (Real.pi / b) := by
        intro k hk
        simp only [g, (Finset.mem_erase.mp hk).1, ↓reduceIte, integral_gaussian b]
      rw [Finset.prod_congr rfl hcon, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [her, show (∫ t : ℝ, g j j t) = ∫ t : ℝ, t ^ 4 * Real.exp (-b * t ^ 2) by simp [g]]
    refine (mul_le_mul_of_nonneg_right (integral_pow_four_mul_exp_le hb)
      (by positivity)).trans_eq ?_
    rw [show 2 * Real.pi / b = 2 * (Real.pi / b) by ring, Real.sqrt_mul (by norm_num),
      mul_assoc (16 / b ^ 2), mul_assoc (Real.sqrt 2), ← pow_succ',
      show (Real.sqrt (Real.pi / b)) ^ 4 = ((Real.sqrt (Real.pi / b)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity)]
    ring
  calc (∫ θ : Fin 4 → ℝ, thetaNormSq θ ^ 2 * Real.exp (-b * thetaNormSq θ))
      ≤ ∫ θ : Fin 4 → ℝ, 4 * ∑ j : Fin 4, ∏ k : Fin 4, g j k (θ k) := hmono
    _ = 4 * ∑ j : Fin 4, ∫ θ : Fin 4 → ℝ, ∏ k : Fin 4, g j k (θ k) := by
        rw [integral_const_mul, integral_finset_sum_local _ fun j _ ↦ hgp j]
    _ ≤ 4 * ∑ _j : Fin 4, (16 * Real.sqrt 2 * Real.pi ^ 2) / b ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hfac j) (by norm_num)
    _ = (256 * Real.sqrt 2 * Real.pi ^ 2) / b ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma nat_cube_mul_five_pow_le (n : ℕ) : n ^ 3 * 5 ^ n ≤ 216 * 8 ^ n := by
  by_cases hn : n ≤ 6
  · calc n ^ 3 * 5 ^ n ≤ 6 ^ 3 * 8 ^ n :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hn 3) (Nat.pow_le_pow_left (by omega) n)
      _ = 216 * 8 ^ n := by norm_num
  · push Not at hn
    have hn6 : 6 ≤ n := by omega
    clear hn
    induction n, hn6 using Nat.le_induction with
    | base => norm_num
    | succ n hn6 ih =>
      have hstep : (n + 1) ^ 3 * 5 ≤ n ^ 3 * 8 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn6
        zify; linarith [show (0 : ℤ) ≤ 3 * (k : ℤ) ^ 3 + 39 * (k : ℤ) ^ 2 + 129 * (k : ℤ) + 13
          by positivity]
      calc (n + 1) ^ 3 * 5 ^ (n + 1) = ((n + 1) ^ 3 * 5) * 5 ^ n := by rw [pow_succ']; ring
        _ ≤ (n ^ 3 * 8) * 5 ^ n := Nat.mul_le_mul_right _ hstep
        _ = 8 * (n ^ 3 * 5 ^ n) := by ring
        _ ≤ 8 * (216 * 8 ^ n) := Nat.mul_le_mul_left _ ih
        _ = 216 * 8 ^ (n + 1) := by rw [pow_succ']; ring

private lemma rpow_neg_three {x : ℝ} (hx : 0 ≤ x) : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast]

/-- **Claim 6.2 (`\label{clm:int-close}`, `energy.tex:58--63, 76--123`)**: for `n ≥ 3`,
`∫_{\Theta_{\mathrm{close}}} ‖G(θ)‖ dθ ≪ N^3 n^{-3}`. -/
theorem integral_close_estimate :
    ∃ C > 0, ∀ n : ℕ, 3 ≤ n →
      ∫ θ in closeRegion closeThreshold, ‖energyDiffTorus n θ‖ ≤
        C * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, hdiff, hbase, hdom⟩ := central_behavior
  let α : ℝ := min c₁ (1 / Real.pi ^ 2)
  have hα : 0 < α := lt_min hc₁ (by positivity)
  let α' : ℝ := α / 2
  have hα' : 0 < α' := half_pos hα
  let K₁ : ℝ := C₁ * (1 / 4) * (256 * Real.sqrt 2 * Real.pi ^ 2 / α' ^ 4)
  let K₂ : ℝ := 3 * (2 * Real.pi) ^ 4 * 216
  let C : ℝ := (K₁ + K₂) * (8 / 7 : ℝ) ^ 3
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hpt : ∀ θ ∈ closeRegion closeThreshold,
      ‖energyDiffTorus n θ‖ ≤
        (n : ℝ) * (C₁ / 4) * (8 : ℝ) ^ n *
            (thetaNormSq θ ^ 2 * Real.exp (-(α' * (n : ℝ)) * thetaNormSq θ)) +
          3 * (5 : ℝ) ^ n := fun θ hθ ↦ by
    have hS : 0 ≤ thetaNormSq θ := thetaNormSq_nonneg θ
    have hb_le : ‖baselineEval (torusPoint θ)‖ ≤ 8 * Real.exp (-α * thetaNormSq θ) :=
      (hbase θ (closeRegion_subset_torusCube _ hθ)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          rw [neg_div]
          have hle : α * thetaNormSq θ ≤ thetaNormSq θ / Real.pi ^ 2 :=
            (mul_le_mul_of_nonneg_right (min_le_right c₁ (1 / Real.pi ^ 2)) hS).trans_eq
              (by ring)
          linarith))
        (by norm_num))
    have hd_le : ‖dominantEigenvalue (torusPoint θ)‖ ≤ 8 * Real.exp (-α * thetaNormSq θ) :=
      (hdom θ hθ).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          have hle : α * thetaNormSq θ ≤ c₁ * thetaNormSq θ :=
            mul_le_mul_of_nonneg_right (min_le_left c₁ (1 / Real.pi ^ 2)) hS
          linarith))
        (by norm_num))
    have hpow_sum :
        ‖dominantEigenvalue (torusPoint θ)‖ ^ (n - 1) +
            ‖baselineEval (torusPoint θ)‖ ^ (n - 1) ≤
          2 * (8 : ℝ) ^ (n - 1) * Real.exp (-(α' * (n : ℝ)) * thetaNormSq θ) := by
      have hsub : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn1]
        linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 2 ≤ n)]
      have hexp_le : (Real.exp (-α * thetaNormSq θ)) ^ (n - 1) ≤
          Real.exp (-(α' * (n : ℝ)) * thetaNormSq θ) := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hmul : α' * (n : ℝ) ≤ α * ((n - 1 : ℕ) : ℝ) := by
          dsimp [α']; linarith [mul_le_mul_of_nonneg_left hsub hα.le]
        nlinarith [mul_le_mul_of_nonneg_right hmul hS]
      have h1 : ‖dominantEigenvalue (torusPoint θ)‖ ^ (n - 1) ≤
          (8 : ℝ) ^ (n - 1) * Real.exp (-(α' * (n : ℝ)) * thetaNormSq θ) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hd_le (n - 1)).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have h2 : ‖baselineEval (torusPoint θ)‖ ^ (n - 1) ≤
          (8 : ℝ) ^ (n - 1) * Real.exp (-(α' * (n : ℝ)) * thetaNormSq θ) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hb_le (n - 1)).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      linarith
    have h8pow : (8 : ℝ) ^ (n - 1) = (8 : ℝ) ^ n / 8 := by
      have : (8 : ℝ) ^ n = (8 : ℝ) ^ (n - 1) * 8 := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
        ring
      linarith
    refine (norm_energyDiffTorus_le_close hn1 hθ).trans ?_
    have hfirst :
        (n : ℝ) * ‖dominantEigenvalue (torusPoint θ) - baselineEval (torusPoint θ)‖ *
            (‖dominantEigenvalue (torusPoint θ)‖ ^ (n - 1) +
              ‖baselineEval (torusPoint θ)‖ ^ (n - 1)) ≤
          (n : ℝ) * (C₁ * thetaNormSq θ ^ 2) *
            (2 * ((8 : ℝ) ^ n / 8) * Real.exp (-(α' * (n : ℝ)) * thetaNormSq θ)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hdiff θ hθ) hn_pos.le) ?_
        (add_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) (by positivity)
      rwa [← h8pow]
    exact add_le_add (hfirst.trans_eq (show
      (n : ℝ) * (C₁ * thetaNormSq θ ^ 2) *
          (2 * ((8 : ℝ) ^ n / 8) * Real.exp (-(α' * (n : ℝ)) * thetaNormSq θ)) =
        (n : ℝ) * (C₁ / 4) * (8 : ℝ) ^ n *
          (thetaNormSq θ ^ 2 * Real.exp (-(α' * (n : ℝ)) * thetaNormSq θ)) by ring)) le_rfl
  let F : (Fin 4 → ℝ) → ℝ := fun θ ↦
    thetaNormSq θ ^ 2 * Real.exp (-(α' * (n : ℝ)) * thetaNormSq θ)
  let A : ℝ := (n : ℝ) * (C₁ / 4) * (8 : ℝ) ^ n
  have hA : 0 ≤ A := by positivity
  have hF_int : Integrable F := integrable_thetaNormSq_sq_mul_exp (mul_pos hα' hn_pos)
  have hF_nn : 0 ≤ᵐ[volume] F := Filter.Eventually.of_forall fun θ ↦
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hfin : volume (closeRegion closeThreshold) < ⊤ :=
    (measure_mono (closeRegion_subset_torusCube _)).trans_lt
      (by rw [volume_torusCube]; exact ENNReal.ofReal_lt_top)
  have hconst_int : IntegrableOn (fun _ : Fin 4 → ℝ ↦ 3 * (5 : ℝ) ^ n)
      (closeRegion closeThreshold) := integrableOn_const (hs := hfin.ne)
  have hclose_int : IntegrableOn (fun θ ↦ A * F θ + 3 * (5 : ℝ) ^ n)
      (closeRegion closeThreshold) :=
    (hF_int.integrableOn.const_mul A).add hconst_int
  have hint_mono :
      (∫ θ in closeRegion closeThreshold, ‖energyDiffTorus n θ‖) ≤
        (∫ θ in closeRegion closeThreshold, A * F θ) +
          ∫ _θ in closeRegion closeThreshold, 3 * (5 : ℝ) ^ n := by
    refine (setIntegral_mono_on (integrableOn_norm_energyDiffTorus n |>.mono_set
      (closeRegion_subset_torusCube _)) hclose_int (closeRegion_measurableSet _) hpt).trans_eq ?_
    exact integral_add (hF_int.integrableOn.const_mul A) hconst_int
  have hterm1 : (∫ θ in closeRegion closeThreshold, A * F θ) ≤
      K₁ * (8 : ℝ) ^ n * (n : ℝ) ^ (-3 : ℝ) := by
    rw [integral_const_mul]
    have hset : (∫ θ in closeRegion closeThreshold, F θ) ≤ ∫ θ : Fin 4 → ℝ, F θ :=
      setIntegral_le_integral hF_int hF_nn
    have h4d := (integral_thetaNormSq_sq_mul_exp_le (mul_pos hα' hn_pos)).trans_eq (by rw [mul_pow])
    refine (mul_le_mul_of_nonneg_left (hset.trans h4d) hA).trans_eq ?_
    dsimp [A, K₁]
    rw [rpow_neg_three hn_pos.le]
    field_simp [hn_pos.ne', hα'.ne']
  have hterm2 : (∫ _θ in closeRegion closeThreshold, 3 * (5 : ℝ) ^ n) ≤
      K₂ * (8 : ℝ) ^ n * (n : ℝ) ^ (-3 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul]
    have hvol : volume.real (closeRegion closeThreshold) ≤ (2 * Real.pi) ^ 4 := by
      have hle : volume (closeRegion closeThreshold) ≤ volume torusCube :=
        measure_mono (closeRegion_subset_torusCube _)
      have hreal := ENNReal.toReal_mono (by rw [volume_torusCube]; exact ENNReal.ofReal_ne_top) hle
      simpa [Measure.real, volume_torusCube, ENNReal.toReal_ofReal (by positivity :
        0 ≤ (2 * Real.pi) ^ 4)] using hreal
    have h58 : (5 : ℝ) ^ n ≤ 216 * (8 : ℝ) ^ n * (n : ℝ) ^ (-3 : ℝ) := by
      rw [rpow_neg_three hn_pos.le, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hn_pos 3)]
      have hnat : (n : ℝ) ^ 3 * (5 : ℝ) ^ n ≤ 216 * (8 : ℝ) ^ n := by
        exact_mod_cast nat_cube_mul_five_pow_le n
      linarith
    calc volume.real (closeRegion closeThreshold) * (3 * (5 : ℝ) ^ n)
        ≤ (2 * Real.pi) ^ 4 * (3 * (216 * (8 : ℝ) ^ n * (n : ℝ) ^ (-3 : ℝ))) :=
          mul_le_mul hvol (mul_le_mul_of_nonneg_left h58 (by norm_num)) (by positivity)
            (by positivity)
      _ = K₂ * (8 : ℝ) ^ n * (n : ℝ) ^ (-3 : ℝ) := by dsimp [K₂]; ring
  calc (∫ θ in closeRegion closeThreshold, ‖energyDiffTorus n θ‖)
      ≤ (K₁ + K₂) * (8 : ℝ) ^ n * (n : ℝ) ^ (-3 : ℝ) := by linarith [hint_mono, hterm1, hterm2]
    _ ≤ (K₁ + K₂) * ((8 / 7 : ℝ) ^ 3 * (modulus n : ℝ) ^ 3) * (n : ℝ) ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (eight_pow_le_eight_div_seven_cubed_mul_modulus_cubed hn) (by positivity)) (by positivity)
    _ = C * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) := by dsimp [C]; ring

/-! ### 3. Far-region spectral-gap integral bound (`\label{clm:int-far}`) -/

/-- **Claim 6.3 (`\label{clm:int-far}`, `energy.tex:65--70, 126--166`)**: for `n ≥ 3`,
`∫_{\Theta_{\mathrm{far}}} ‖G(θ)‖ dθ ≪ N^3 \exp(-c n)`. -/
theorem integral_far_estimate :
    ∃ C > 0, ∃ c > 0, ∀ n : ℕ, 3 ≤ n →
      ∫ θ in farRegion closeThreshold, ‖energyDiffTorus n θ‖ ≤
        C * (modulus n : ℝ) ^ 3 * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨c₀, hc₀, hspec⟩ := small_faraway closeThreshold_pos
  let c : ℝ := min c₀ (closeThreshold ^ 2 / 8)
  have hc : 0 < c := lt_min hc₀ (div_pos (sq_pos_of_pos closeThreshold_pos) (by norm_num))
  let C : ℝ := 5 * (2 * Real.pi) ^ 4 * (8 / 7 : ℝ) ^ 3
  refine ⟨C, by positivity, c, hc, fun n hn ↦ ?_⟩
  have hpt : ∀ θ ∈ farRegion closeThreshold,
      ‖energyDiffTorus n θ‖ ≤ 5 * (8 : ℝ) ^ n * Real.exp (-c * (n : ℝ)) := fun θ hθ ↦ by
    have htr : ‖((collisionMatrixFin4 (torusPoint θ)) ^ n).trace‖ ≤
        4 * (8 : ℝ) ^ n * Real.exp (-c * (n : ℝ)) := by
      have h1 :=
        norm_trace_pow_le_four_mul_spectralRadius_pow (collisionMatrixFin4 (torusPoint θ)) n
      have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg (hspec θ hθ) n
      have h3 : Real.exp (-c₀ * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_left c₀ (closeThreshold ^ 2 / 8)])
      rw [mul_pow, ← Real.exp_nat_mul, show (n : ℝ) * -c₀ = -c₀ * (n : ℝ) by ring] at h2
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)))
    have hbase : ‖baselineEval (torusPoint θ) ^ n‖ ≤
        (8 : ℝ) ^ n * Real.exp (-c * (n : ℝ)) := by
      rw [norm_pow]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_baselineEval_torusPoint_le_far closeThreshold_pos hθ) n
      have h2 : Real.exp (-(closeThreshold ^ 2 / 8) * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_right c₀ (closeThreshold ^ 2 / 8)])
      rw [mul_pow, ← Real.exp_nat_mul, show (n : ℝ) * (-closeThreshold ^ 2 / 8) =
        -(closeThreshold ^ 2 / 8) * (n : ℝ) by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [energyDiffTorus_def]
    exact (norm_sub_le _ _).trans (by linarith)
  have hfin : volume (farRegion closeThreshold) < ⊤ :=
    (measure_mono (farRegion_subset_torusCube _)).trans_lt
      (by rw [volume_torusCube]; exact ENNReal.ofReal_lt_top)
  have hint_mono :
      (∫ θ in farRegion closeThreshold, ‖energyDiffTorus n θ‖) ≤
        ∫ _θ in farRegion closeThreshold, 5 * (8 : ℝ) ^ n * Real.exp (-c * (n : ℝ)) :=
    setIntegral_mono_on
      ((integrableOn_norm_energyDiffTorus n).mono_set (farRegion_subset_torusCube _))
      (integrableOn_const (hs := hfin.ne)) (farRegion_measurableSet _) hpt
  have hvol : volume.real (farRegion closeThreshold) ≤ (2 * Real.pi) ^ 4 := by
    have hle : volume (farRegion closeThreshold) ≤ volume torusCube :=
      measure_mono (farRegion_subset_torusCube _)
    have hreal := ENNReal.toReal_mono (by rw [volume_torusCube]; exact ENNReal.ofReal_ne_top) hle
    simpa [Measure.real, volume_torusCube, ENNReal.toReal_ofReal (by positivity :
      0 ≤ (2 * Real.pi) ^ 4)] using hreal
  rw [setIntegral_const, smul_eq_mul] at hint_mono
  calc (∫ θ in farRegion closeThreshold, ‖energyDiffTorus n θ‖)
      ≤ (2 * Real.pi) ^ 4 * (5 * (8 : ℝ) ^ n * Real.exp (-c * (n : ℝ))) :=
        hint_mono.trans (mul_le_mul_of_nonneg_right hvol (by positivity))
    _ ≤ (2 * Real.pi) ^ 4 * (5 * ((8 / 7 : ℝ) ^ 3 * (modulus n : ℝ) ^ 3) *
          Real.exp (-c * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (eight_pow_le_eight_div_seven_cubed_mul_modulus_cubed hn) (by norm_num))
          (Real.exp_pos _).le) (by positivity)
    _ = C * (modulus n : ℝ) ^ 3 * Real.exp (-c * (n : ℝ)) := by dsimp [C]; ring

/-! ### 4. Main energy theorem (`\label{thm:energy}`) and two-sided `thm:lower` -/

private lemma exp_neg_mul_le_rpow_neg_three {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-c * (n : ℝ)) ≤ (27 / c ^ 3) * (n : ℝ) ^ (-3 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (c / 3) * (n : ℝ) ≤ Real.exp ((c / 3) * (n : ℝ)) := by
    linarith [Real.add_one_le_exp ((c / 3) * (n : ℝ))]
  have h3 : ((c / 3) * (n : ℝ)) ^ 3 ≤ Real.exp (c * (n : ℝ)) := by
    have hpow := pow_le_pow_left₀ (by positivity) h1 3
    rwa [← Real.exp_nat_mul,
      show ((3 : ℕ) : ℝ) * ((c / 3) * (n : ℝ)) = c * (n : ℝ) by push_cast; ring] at hpow
  rw [neg_mul, Real.exp_neg, rpow_neg_three hn_pos.le]
  refine (inv_anti₀ (by positivity) h3).trans_eq ?_
  field_simp [hc.ne', hn_pos.ne']
  ring

/-- **Theorem 3, additive-energy form (`\label{thm:energy}`, `intro.tex:122--131`,
`energy.tex:6--20`)**: uniformly for `n ≥ 3` and `w ∈ weightRange n`,
`0 ≤ E(S_w) - binom n w ^ 4 / N ≤ C N^3 n^{-3}`. -/
theorem excess_addEnergy_upper :
    ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ w ∈ weightRange n,
      0 ≤ (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
          ((n.choose w : ℝ) ^ 4 / (modulus n : ℝ)) ∧
        |(Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
          ((n.choose w : ℝ) ^ 4 / (modulus n : ℝ))| ≤
          C * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨C₁, hC₁, hclose⟩ := integral_close_estimate
  obtain ⟨C₂, hC₂, c, hc, hfar⟩ := integral_far_estimate
  let C : ℝ := (2 * Real.pi) ^ (-4 : ℝ) * (C₁ + C₂ * (27 / c ^ 3))
  refine ⟨C, by positivity, fun n hn w hw ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := energy_sub_modulus_baseline_bounds hw
  rw [← div_eq_mul_inv] at hlow hup
  refine ⟨hlow, ?_⟩
  rw [abs_of_nonneg hlow]
  have htorus := abs_coeff_energyDiffPoly_le_torusIntegral n w
  rw [integral_norm_energyDiffTorus_eq_add n closeThreshold] at htorus
  have hsum :
      (∫ θ in closeRegion closeThreshold, ‖energyDiffTorus n θ‖) +
          (∫ θ in farRegion closeThreshold, ‖energyDiffTorus n θ‖) ≤
        (C₁ + C₂ * (27 / c ^ 3)) * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) := by
    have hf := (hfar n hn).trans (mul_le_mul_of_nonneg_left
      (exp_neg_mul_le_rpow_neg_three hc (by omega)) (by positivity))
    linarith [hclose n hn]
  calc (Finset.addEnergy (hammingSlice n w) (hammingSlice n w) : ℝ) -
        ((n.choose w : ℝ) ^ 4 / (modulus n : ℝ))
      ≤ (energyDiffPoly n).coeff (diagMonomial w) := hup
    _ ≤ |(energyDiffPoly n).coeff (diagMonomial w)| := le_abs_self _
    _ ≤ (2 * Real.pi) ^ (-4 : ℝ) *
          ((∫ θ in closeRegion closeThreshold, ‖energyDiffTorus n θ‖) +
            (∫ θ in farRegion closeThreshold, ‖energyDiffTorus n θ‖)) := htorus
    _ ≤ (2 * Real.pi) ^ (-4 : ℝ) *
          ((C₁ + C₂ * (27 / c ^ 3)) * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) := by dsimp [C]; ring

/-- **Theorem 3, fourth-moment form (`\label{thm:energy}`, `intro.tex:122--126`,
`energy.tex:11--14`)**: uniformly for `n ≥ 3` and `w ∈ weightRange n`,
`∑_{t ≠ 0} ‖Ŝ_w(t)‖^4 ≤ C n^{-3}`. -/
theorem nonzero_fourth_moment_upper :
    ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ w ∈ weightRange n,
      ∑ t ∈ nonzeroResidues n, ‖sliceFourier n w t‖ ^ 4 ≤ C * (n : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨C, hC, hupper⟩ := excess_addEnergy_upper
  refine ⟨C, hC, fun n hn w hw ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hN_pos : (0 : ℝ) < (modulus n : ℝ) := modulus_cast_pos hn1
  have hid := addEnergy_eq_baseline_add_nonzero_fourth_moment hn1 (hammingSlice n w)
  simp_rw [← sliceFourier_apply, card_hammingSlice hw] at hid
  obtain ⟨hnn, habs⟩ := hupper n hn w hw
  rw [abs_of_nonneg hnn, hid, add_sub_cancel_left] at habs
  refine le_of_mul_le_mul_left ?_ (pow_pos hN_pos 3)
  linarith [habs]

/-- **Theorem 4, two-sided additive-energy optimality (`\label{thm:lower}`, `intro.tex:135--145`)**:
at `w_n = optimalWeight n`, `E(S_{w_n}) - |S_{w_n}|^4 / N ≍ N^3 n^{-3}` for all `n ≥ 5`. -/
theorem excess_addEnergy_optimal_asymp :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 5 ≤ n →
      c₁ * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) ≤
        (Finset.addEnergy (hammingSlice n (optimalWeight n))
          (hammingSlice n (optimalWeight n)) : ℝ) -
          ((hammingSlice n (optimalWeight n)).card : ℝ) ^ 4 / (modulus n : ℝ) ∧
        (Finset.addEnergy (hammingSlice n (optimalWeight n))
          (hammingSlice n (optimalWeight n)) : ℝ) -
          ((hammingSlice n (optimalWeight n)).card : ℝ) ^ 4 / (modulus n : ℝ) ≤
          c₂ * (modulus n : ℝ) ^ 3 * (n : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨c₁, hc₁, hlow⟩ := excess_addEnergy_lower
  obtain ⟨c₂, hc₂, hup⟩ := excess_addEnergy_upper
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn ↦ ?_⟩
  have hw := optimalWeight_mem_weightRange hn
  have hbound := (hup n (by omega) (optimalWeight n) hw).2
  rw [card_hammingSlice hw]
  exact ⟨by rw [← card_hammingSlice hw]; exact hlow n hn, (le_abs_self _).trans hbound⟩

/-- **Theorem 4, two-sided fourth-moment optimality (`\label{thm:lower}`, `intro.tex:135--145`)**:
at `w_n = optimalWeight n`, `∑_{t ≠ 0} ‖Ŝ_{w_n}(t)‖^4 ≍ n^{-3}` for all `n ≥ 5`. -/
theorem nonzero_fourth_moment_optimal_asymp :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 5 ≤ n →
      c₁ * (n : ℝ) ^ (-3 : ℝ) ≤
        ∑ t ∈ nonzeroResidues n, ‖sliceFourier n (optimalWeight n) t‖ ^ 4 ∧
        ∑ t ∈ nonzeroResidues n, ‖sliceFourier n (optimalWeight n) t‖ ^ 4 ≤
          c₂ * (n : ℝ) ^ (-3 : ℝ) := by
  obtain ⟨c₁, hc₁, hlow⟩ := nonzero_fourth_moment_lower
  obtain ⟨c₂, hc₂, hup⟩ := nonzero_fourth_moment_upper
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn ↦
    ⟨hlow n hn, hup n (by omega) _ (optimalWeight_mem_weightRange hn)⟩⟩

end Papers.arxiv_2609_08056
