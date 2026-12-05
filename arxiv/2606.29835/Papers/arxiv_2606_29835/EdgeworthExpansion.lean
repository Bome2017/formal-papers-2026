module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buxin Su, Weijie Su, Chendi Wang, "A
   Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial
   Census", arXiv:2606.29835 (v1), https://arxiv.org/abs/2606.29835v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DiscreteGaussianSubgaussian
public import Papers.arxiv_2606_29835.EdgeworthBounds
public import Papers.arxiv_2606_29835.EdgeworthCosine
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Edgeworth Uniform Error Bounds and Asymptotic $O(m^{-3/2})$ Rate

This module establishes the characteristic-function identity and the uniform Edgeworth error bounds
from Section 6 and Appendices A.1 and E of Su, Su, and Wang (*A Sieve-Accelerated Quadrature Method
for Exact Privacy Accounting in the 2020 U.S. Decennial Census*, `arXiv:2606.29835v1`):

1. **Characteristic-function representations (`eqn:char_func`)**: `eqn_char_func` establishes both
   the lattice Fourier ratio and the Poisson-summation ratio for the standardized sum $S_m$.
2. **Explicit Edgeworth bound (`thm:edgeworth`, `eqn:edgeworth_bound`)**: `edgeworthBound` and
   `thm_edgeworth_bound` combine the remainder splitting
   (`edgeworthRemainder_le_lambda1_add_lambda2`, `lambda1_le_lambda3_add_lambda4`) with
   `lemma_omega2`, `lemma_omega3`, and `lemma_omega4`.
3. **Asymptotic $O(m^{-3/2})$ rate (`thm:edgeworth`, `eqn:edgeworth_order`)**: `thm_edgeworth_order`
   specializes `thm_edgeworth_bound` at $c = 2$ for large $m$ and bounds small $m$ uniformly.

## Main declarations

- `Papers.arxiv_2606_29835.eqn_char_func`
- `Papers.arxiv_2606_29835.edgeworthBound`, `Papers.arxiv_2606_29835.edgeworthBound_def`,
  `Papers.arxiv_2606_29835.edgeworthBound_apply`, `Papers.arxiv_2606_29835.thm_edgeworth_bound`
- `Papers.arxiv_2606_29835.thm_edgeworth_order`

## Source correspondence

- `arxiv_sections/06_theory.tex` (`thm:edgeworth`, `eqn:edgeworth_bound`, `eqn:edgeworth_order`) and
  `arxiv_sections/08_appendix.tex` (`eqn:char_func`).

## Formalization Notes

See `README.md#formalization-notes` Item 3 (explicit threshold regime $0 \le c$ and
$c\sqrt{\log m} \le \pi B_m$ in
`thm_edgeworth_bound`; `thm_edgeworth_order` is completely unconditional on `c`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_29835

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Topology

/-! ### Characteristic function identities (`eqn:char_func`) -/
section CharFuncIdentities

/-- **Characteristic function representations of $S_m$ (`eqn:char_func`)**: for $m \ge 1$,
$\sigma > 0$, and $t \in \mathbb{R}$, the characteristic function $f_{S_m}(t)$ equals both the
$m$-th power of the discrete Gaussian Fourier series ratio and the $m$-th power of its Poisson
summation ratio. -/
theorem eqn_char_func {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    charFun ((Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ).map
        (fun x : Fin m → ℤ ↦ (∑ i : Fin m, (x i : ℝ)) / stdScale m σ)) t =
      ((∑' u : ℤ, ((Real.exp (-(u : ℝ) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((t / stdScale m σ : ℝ) : ℂ) * (u : ℂ))) /
        ((∑' u : ℤ, Real.exp (-(u : ℝ) ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)) ^ m ∧
    charFun ((Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ).map
        (fun x : Fin m → ℤ ↦ (∑ i : Fin m, (x i : ℝ)) / stdScale m σ)) t =
      ((∑' u : ℤ, ((Real.exp (-σ ^ 2 * (t / stdScale m σ - 2 * Real.pi * (u : ℝ)) ^ 2 / 2) :
            ℝ) : ℂ)) /
        ((∑' u : ℤ, Real.exp (-2 * σ ^ 2 * Real.pi ^ 2 * (u : ℝ) ^ 2) : ℝ) : ℂ)) ^ m := by
  let s : ℝ := t / stdScale m σ
  have hcf := charFun_stdSum_eq hm hσ t
  have hZ_def : Real.gaussianLatticeSum 0 σ =
      ∑' u : ℤ, Real.exp (-(u : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    rw [Real.gaussianLatticeSum_def]
    refine tsum_congr fun u ↦ ?_
    simp only [sub_zero]
  refine ⟨?_, ?_⟩
  · rw [hcf, discreteGaussianCharFun_def]
    simp only [hσ, ↓reduceIte, hZ_def]
  · rw [hcf, discreteGaussianCharFun_eq_poisson hσ (s : ℂ)]
    have hZ_pois : Real.gaussianLatticeSum 0 σ =
        Real.sqrt (2 * Real.pi) * σ *
          ∑' u : ℤ, Real.exp (-2 * σ ^ 2 * Real.pi ^ 2 * (u : ℝ) ^ 2) := by
      rw [Real.gaussianLatticeSum_eq_poisson 0 hσ.ne', abs_of_pos hσ]
      congr 1
      refine tsum_congr fun u ↦ ?_
      simp only [mul_zero, Real.cos_zero, mul_one]
      congr 1
      ring
    have hpre_pos : 0 < Real.sqrt (2 * Real.pi) * σ :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ
    have hsum_pos : 0 < ∑' u : ℤ, Real.exp (-2 * σ ^ 2 * Real.pi ^ 2 * (u : ℝ) ^ 2) := by
      have hpos := Real.gaussianLatticeSum_pos 0 hσ.ne'
      rw [hZ_pois] at hpos
      exact pos_of_mul_pos_right hpos hpre_pos.le
    have hterm (u : ℤ) :
        Complex.exp (-((σ : ℂ) ^ 2 * ((s : ℂ) - 2 * Real.pi * (u : ℂ)) ^ 2 / 2)) =
          ((Real.exp (-σ ^ 2 * (s - 2 * Real.pi * (u : ℝ)) ^ 2 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    congr 1
    rw [hZ_pois, Complex.ofReal_div]
    dsimp only [s]
    simp_rw [Complex.ofReal_mul]
    have hsqrtC : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hsumC : ((∑' u : ℤ, Real.exp (-2 * σ ^ 2 * Real.pi ^ 2 * (u : ℝ) ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsum_pos.ne'
    field_simp [hsqrtC, hσC, hsumC]

end CharFuncIdentities

/-! ### Explicit Edgeworth error bound (`thm:edgeworth`, `eqn:edgeworth_bound`) -/
section EdgeworthExplicitBound

/-- Explicit uniform upper bound `eqn:edgeworth_bound` on $\sup_{y \in \mathbb{Z}/B_m} R_m(y)$
for threshold parameter $c \ge 0$ (`thm:edgeworth`). -/
def edgeworthBound (m : ℕ) (σ c : ℝ) : ℝ :=
  (m : ℝ) ^ (-(1 / 2 : ℝ)) *
      (1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^
        (1 / 2 : ℝ))) *
      (∫ ζ in Ioi (c * Real.sqrt (Real.log m)),
        Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) +
    (m : ℝ) ^ (-(1 / 2 : ℝ)) *
      (1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^
        (1 / 2 : ℝ))) *
      (∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log m)), Real.exp (-ζ ^ 2 / 2) *
        (edgeworthLambda5' m σ c ζ + edgeworthLambda6' m σ c ζ + edgeworthLambda7' m σ c ζ)) +
    Real.exp (-c ^ 2 / 2 * Real.log m + ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) /
      (2 * theta0 ^ 3)) * 8 * c ^ 3 * absMomentRatio 3 σ *
      ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ)))

/-- Definitional unfolding of `edgeworthBound`. -/
lemma edgeworthBound_def (m : ℕ) (σ c : ℝ) :
    edgeworthBound m σ c =
      (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^
            (1 / 2 : ℝ))) *
          (∫ ζ in Ioi (c * Real.sqrt (Real.log m)),
            Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) +
        (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^
            (1 / 2 : ℝ))) *
          (∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log m)), Real.exp (-ζ ^ 2 / 2) *
            (edgeworthLambda5' m σ c ζ + edgeworthLambda6' m σ c ζ + edgeworthLambda7' m σ c ζ)) +
        Real.exp (-c ^ 2 / 2 * Real.log m + ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) /
          (2 * theta0 ^ 3)) * 8 * c ^ 3 * absMomentRatio 3 σ *
          ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ))) := rfl

/-- Evaluation lemma for `edgeworthBound`. -/
@[simp] lemma edgeworthBound_apply (m : ℕ) (σ c : ℝ) :
    edgeworthBound m σ c =
      (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^
            (1 / 2 : ℝ))) *
          (∫ ζ in Ioi (c * Real.sqrt (Real.log m)),
            Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) +
        (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^
            (1 / 2 : ℝ))) *
          (∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log m)), Real.exp (-ζ ^ 2 / 2) *
            (edgeworthLambda5' m σ c ζ + edgeworthLambda6' m σ c ζ + edgeworthLambda7' m σ c ζ)) +
        Real.exp (-c ^ 2 / 2 * Real.log m + ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) /
          (2 * theta0 ^ 3)) * 8 * c ^ 3 * absMomentRatio 3 σ *
          ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ))) := rfl

private lemma inv_pi_stdScale_eq {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    1 / (Real.pi * stdScale m σ) =
      (m : ℝ) ^ (-(1 / 2 : ℝ)) *
        (1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^
          (1 / 2 : ℝ))) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hκ2_pos := cumulant_two_discreteGaussian_pos hσ
  have hB_eq : stdScale m σ =
      (m : ℝ) ^ (1 / 2 : ℝ) * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^
        (1 / 2 : ℝ) := by
    rw [stdScale_apply, ← cumulant_two_eq_variance (by simp), Real.sqrt_mul hm_pos.le,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [hB_eq, Real.rpow_neg hm_pos.le]
  have hm_ne : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have hκ_ne : cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hκ2_pos _).ne'
  field_simp [Real.pi_ne_zero, hm_ne, hκ_ne]

private lemma abs_pow_two_mul_local (x : ℝ) (p : ℕ) : |x| ^ (2 * p) = x ^ (2 * p) := by
  rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg (even_two_mul p) x)]

private lemma integrable_abs_pow_mul_exp_neg_mul_sq (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable fun x : ℝ ↦ |x| ^ n * Real.exp (-a * x ^ 2) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ |x| ^ n * Real.exp (-a * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq ha
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) < (n : ℝ))).congr_fun
      (fun x hx ↦ by dsimp only; rw [Real.rpow_natCast, abs_of_pos hx]) measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio, neg_zero] using hIoi

private lemma integrable_edgeworth_tail (m : ℕ) (σ : ℝ) :
    Integrable fun ζ : ℝ ↦
      Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) := by
  have h0 : Integrable fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 2) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq (1 / 2) (by norm_num) 0).congr
      (Eventually.of_forall fun ζ ↦ by
        simp only [pow_zero, one_mul, show -(1 / 2 : ℝ) * ζ ^ 2 = -ζ ^ 2 / 2 by ring])
  have h4 : Integrable fun ζ : ℝ ↦ ζ ^ 4 * Real.exp (-ζ ^ 2 / 2) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq (1 / 2) (by norm_num) 4).congr
      (Eventually.of_forall fun ζ ↦ by
        dsimp only
        rw [show (4 : ℕ) = 2 * 2 from rfl, abs_pow_two_mul_local ζ 2,
          show -(1 / 2 : ℝ) * ζ ^ 2 = -ζ ^ 2 / 2 by ring])
  exact (h0.add (h4.const_mul (cumulantRatio 4 σ / (24 * (m : ℝ))))).congr
    (Eventually.of_forall fun ζ ↦ by simp only [Pi.add_apply]; ring)

private lemma setIntegral_interval_add_Ioi {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioi a)) :
    (∫ ζ in a..b, f ζ) + ∫ ζ in Ioi b, f ζ = ∫ ζ in Ioi a, f ζ := by
  rw [intervalIntegral.integral_of_le hab]
  have hunion : Ioc a b ∪ Ioi b = Ioi a := Ioc_union_Ioi_eq_Ioi hab
  have hdisj : Disjoint (Ioc a b) (Ioi b) := Ioc_disjoint_Ioi_same
  have h1 : IntegrableOn f (Ioc a b) := hf.mono_set Ioc_subset_Ioi_self
  have h2 : IntegrableOn f (Ioi b) := hf.mono_set (Ioi_subset_Ioi hab)
  rw [← setIntegral_union hdisj measurableSet_Ioi h1 h2, hunion]

/-- **Explicit uniform Edgeworth bound (`thm:edgeworth`, `eqn:edgeworth_bound`)**: for `m ≥ 1`,
`σ > 0`, `c ≥ 0` satisfying $U^m(c) < 1$ and $c\sqrt{\log m} \le \pi B_m$, both every
pointwise remainder $R_m(k / B_m)$ ($k \in \mathbb{Z}$) and the supremum
$\sup_{y \in \mathbb{Z}/B_m} R_m(y)$ are bounded above by `edgeworthBound m σ c`. -/
theorem thm_edgeworth_bound {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) {c : ℝ} (hc : 0 ≤ c)
    (hUm : edgeworthUpperUm m σ c < 1)
    (hcb : c * Real.sqrt (Real.log m) ≤ Real.pi * stdScale m σ) :
    (∀ k : ℤ, edgeworthRemainder m σ ((k : ℝ) / stdScale m σ) ≤ edgeworthBound m σ c) ∧
      sSup (Set.range fun k : ℤ ↦ edgeworthRemainder m σ ((k : ℝ) / stdScale m σ)) ≤
        edgeworthBound m σ c := by
  have h_all : ∀ k : ℤ, edgeworthRemainder m σ ((k : ℝ) / stdScale m σ) ≤ edgeworthBound m σ c := by
    intro k
    let y : ℝ := (k : ℝ) / stdScale m σ
    have h12 := edgeworthRemainder_le_lambda1_add_lambda2 hm hσ k
    have h34 := lambda1_le_lambda3_add_lambda4 m σ c
    have ho2 := lemma_omega2 hm hσ y
    dsimp only [y] at ho2
    have ho3 := lemma_omega3 hm hσ hc hUm
    have ho4 := lemma_omega4 hm hσ hc hcb
    have hsum_int :
        (∫ ζ in (c * Real.sqrt (Real.log m))..(Real.pi * stdScale m σ),
            Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) +
          (∫ ζ in Ioi (Real.pi * stdScale m σ),
            Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) =
          ∫ ζ in Ioi (c * Real.sqrt (Real.log m)),
            Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) :=
      setIntegral_interval_add_Ioi hcb (integrable_edgeworth_tail m σ).integrableOn
    have hpre := inv_pi_stdScale_eq hm hσ
    rw [edgeworthBound_apply, ← hpre]
    have htail_comb :
        (1 / (Real.pi * stdScale m σ)) *
            (∫ ζ in (c * Real.sqrt (Real.log m))..(Real.pi * stdScale m σ),
              Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) +
          (1 / (Real.pi * stdScale m σ)) *
            (∫ ζ in Ioi (Real.pi * stdScale m σ),
              Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) =
          (1 / (Real.pi * stdScale m σ)) *
            ∫ ζ in Ioi (c * Real.sqrt (Real.log m)),
              Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) := by
      rw [← mul_add, hsum_int]
    calc edgeworthRemainder m σ ((k : ℝ) / stdScale m σ)
        ≤ edgeworthLambda1 m σ + edgeworthLambda2 m σ ((k : ℝ) / stdScale m σ) := h12
      _ ≤ (edgeworthLambda3 m σ c + edgeworthLambda4 m σ c) +
            edgeworthLambda2 m σ ((k : ℝ) / stdScale m σ) :=
          add_le_add h34 le_rfl
      _ ≤ (1 / (Real.pi * stdScale m σ) *
              ∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log m)), Real.exp (-ζ ^ 2 / 2) *
                (edgeworthLambda5' m σ c ζ + edgeworthLambda6' m σ c ζ +
                  edgeworthLambda7' m σ c ζ)) +
            ((1 / (Real.pi * stdScale m σ) *
                ∫ ζ in (c * Real.sqrt (Real.log m))..(Real.pi * stdScale m σ),
                  Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) +
              Real.exp (-c ^ 2 / 2 * Real.log m + ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) /
                (2 * theta0 ^ 3)) * 8 * c ^ 3 * absMomentRatio 3 σ *
                ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ)))) +
            (1 / (Real.pi * stdScale m σ) *
              ∫ ζ in Ioi (Real.pi * stdScale m σ),
                Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) :=
          add_le_add (add_le_add ho3 ho4) ho2
      _ = ((1 / (Real.pi * stdScale m σ) *
              ∫ ζ in (c * Real.sqrt (Real.log m))..(Real.pi * stdScale m σ),
                Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) +
            (1 / (Real.pi * stdScale m σ) *
              ∫ ζ in Ioi (Real.pi * stdScale m σ),
                Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))))) +
            (1 / (Real.pi * stdScale m σ) *
              ∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log m)), Real.exp (-ζ ^ 2 / 2) *
                (edgeworthLambda5' m σ c ζ + edgeworthLambda6' m σ c ζ +
                  edgeworthLambda7' m σ c ζ)) +
            Real.exp (-c ^ 2 / 2 * Real.log m + ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) /
              (2 * theta0 ^ 3)) * 8 * c ^ 3 * absMomentRatio 3 σ *
              ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ))) := by ring
      _ = _ := by rw [htail_comb]
  exact ⟨h_all, csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr h_all)⟩

end EdgeworthExplicitBound

/-! ### Asymptotic $O(m^{-3/2})$ rate (`thm:edgeworth`, `eqn:edgeworth_order`) -/
section EdgeworthAsymptoticOrder

private lemma log_le_two_sqrt {m : ℕ} (hm : 1 ≤ m) : Real.log m ≤ 2 * Real.sqrt m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : Real.log (Real.sqrt m) = (1 / 2 : ℝ) * Real.log m := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hm_pos]
  have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_pos)
  linarith

private lemma log_le_three_cbrt {m : ℕ} (hm : 1 ≤ m) :
    Real.log m ≤ 3 * (m : ℝ) ^ (1 / 3 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : Real.log ((m : ℝ) ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * Real.log m :=
    Real.log_rpow hm_pos _
  have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos (1 / 3 : ℝ))
  linarith

private lemma log_cube_div_le_27 {m : ℕ} (hm : 1 ≤ m) :
    Real.log m ^ 3 / (m : ℝ) ≤ 27 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have h3 := pow_le_pow_left₀ hlog_nn (log_le_three_cbrt hm) 3
  have hrpow : ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  rw [mul_pow, hrpow] at h3
  rw [div_le_iff₀ hm_pos]
  linarith

private lemma log_pow_div_pow_sub_one_le {m p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p) :
    Real.log m ^ p / (m : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hpow : Real.log m ^ p ≤ (2 : ℝ) ^ p * Real.sqrt m ^ p := by
    simpa only [mul_pow] using pow_le_pow_left₀ hlog_nn (log_le_two_sqrt hm) p
  have hsqrt1 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr hm1
  have hsqrt_pow : Real.sqrt m ^ p ≤ (m : ℝ) ^ (p - 1) := by
    calc Real.sqrt m ^ p ≤ Real.sqrt m ^ (2 * (p - 1)) :=
          pow_le_pow_right₀ hsqrt1 (by omega)
      _ = (Real.sqrt m ^ 2) ^ (p - 1) := by rw [pow_mul]
      _ = (m : ℝ) ^ (p - 1) := by rw [Real.sq_sqrt hm_pos.le]
  rw [div_le_iff₀ (pow_pos hm_pos _)]
  calc Real.log m ^ p ≤ (2 : ℝ) ^ p * Real.sqrt m ^ p := hpow
    _ ≤ (2 : ℝ) ^ p * (m : ℝ) ^ (p - 1) := by gcongr

private lemma edgeworthRemainder_small_m_le {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (k : ℤ) :
    edgeworthRemainder m σ ((k : ℝ) / stdScale m σ) ≤
      1 + (1 / Real.sqrt (cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ))) *
        (1 + cumulantRatio 4 σ / 24 * 23) := by
  let μpi := Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ
  have : IsProbabilityMeasure (discreteGaussianMeasure 0 σ) :=
    isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have hpi : IsProbabilityMeasure μpi := inferInstance
  let y : ℝ := (k : ℝ) / stdScale m σ
  have hκ2_pos := cumulant_two_discreteGaussian_pos hσ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hB_pos : 0 < stdScale m σ := stdScale_pos hm hσ
  have hB_ge : Real.sqrt (cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ)) ≤
      stdScale m σ := by
    rw [stdScale_apply, ← cumulant_two_eq_variance (by simp)]
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_left hκ2_pos.le (by exact_mod_cast hm))
  have hinvB : 1 / stdScale m σ ≤
      1 / Real.sqrt (cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ)) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hκ2_pos) hB_ge
  have hsqrt2pi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hexp_bound : ∀ u : ℝ, 0 ≤ u → 1 + u + u ^ 2 / 2 ≤ Real.exp u := fun u hu ↦ by
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    exact h
  have h01 : Real.exp (-y ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg y])
  have h2_bound : y ^ 2 * Real.exp (-y ^ 2 / 2) ≤ 2 := by
    have hle := hexp_bound (y ^ 2 / 2) (by positivity)
    have hmul : y ^ 2 / 2 ≤ Real.exp (y ^ 2 / 2) := by linarith [sq_nonneg (y ^ 2 / 2)]
    rw [show -y ^ 2 / 2 = -(y ^ 2 / 2) by ring, Real.exp_neg]
    have hpos := Real.exp_pos (y ^ 2 / 2)
    rw [mul_inv_le_iff₀ hpos]
    linarith
  have h4_bound : y ^ 4 * Real.exp (-y ^ 2 / 2) ≤ 8 := by
    have hle := hexp_bound (y ^ 2 / 2) (by positivity)
    have hmul : y ^ 4 / 8 ≤ Real.exp (y ^ 2 / 2) := by
      have : (y ^ 2 / 2) ^ 2 / 2 = y ^ 4 / 8 := by ring
      linarith [sq_nonneg y]
    rw [show -y ^ 2 / 2 = -(y ^ 2 / 2) by ring, Real.exp_neg]
    have hpos := Real.exp_pos (y ^ 2 / 2)
    rw [mul_inv_le_iff₀ hpos]
    linarith
  have hpoly_abs :
      |Real.exp (-y ^ 2 / 2) * (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4))| ≤
        1 + cumulantRatio 4 σ / 24 * 23 := by
    have hlam := (cumulantRatio_four_pos hσ).le
    have hpoly_le : |Real.exp (-y ^ 2 / 2) * (3 - 6 * y ^ 2 + y ^ 4)| ≤ 23 := by
      have htri : |Real.exp (-y ^ 2 / 2) * (3 - 6 * y ^ 2 + y ^ 4)| ≤
          3 * Real.exp (-y ^ 2 / 2) + 6 * (y ^ 2 * Real.exp (-y ^ 2 / 2)) +
            y ^ 4 * Real.exp (-y ^ 2 / 2) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |3 - 6 * y ^ 2 + y ^ 4| ≤ 3 + 6 * y ^ 2 + y ^ 4 := by
          calc |3 - 6 * y ^ 2 + y ^ 4| ≤ |3 - 6 * y ^ 2| + |y ^ 4| := abs_add_le _ _
            _ ≤ (|3| + |6 * y ^ 2|) + |y ^ 4| := by gcongr; exact abs_sub _ _
            _ = 3 + 6 * y ^ 2 + y ^ 4 := by
                rw [abs_of_pos (by norm_num), abs_mul, abs_of_pos (by norm_num),
                  abs_of_nonneg (sq_nonneg y), abs_of_nonneg (by positivity)]
        nlinarith [Real.exp_pos (-y ^ 2 / 2)]
      linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlam_m : cumulantRatio 4 σ / (24 * (m : ℝ)) ≤ cumulantRatio 4 σ / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hmul_abs :
        |cumulantRatio 4 σ / (24 * (m : ℝ)) *
          (Real.exp (-y ^ 2 / 2) * (3 - 6 * y ^ 2 + y ^ 4))| ≤
          cumulantRatio 4 σ / 24 * 23 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hlam_m hpoly_le (abs_nonneg _) (by positivity)
    calc |Real.exp (-y ^ 2 / 2) *
            (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4))|
        = |Real.exp (-y ^ 2 / 2) + cumulantRatio 4 σ / (24 * (m : ℝ)) *
            (Real.exp (-y ^ 2 / 2) * (3 - 6 * y ^ 2 + y ^ 4))| := by ring_nf
      _ ≤ |Real.exp (-y ^ 2 / 2)| + |cumulantRatio 4 σ / (24 * (m : ℝ)) *
            (Real.exp (-y ^ 2 / 2) * (3 - 6 * y ^ 2 + y ^ 4))| := abs_add_le _ _
      _ ≤ 1 + cumulantRatio 4 σ / 24 * 23 := by
            rw [abs_of_pos (Real.exp_pos _)]
            exact add_le_add h01 hmul_abs
  have hdiv_le :
      |(1 / stdScale m σ) * (Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
          (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4))| ≤
        (1 / Real.sqrt (cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ))) *
          (1 + cumulantRatio 4 σ / 24 * 23) := by
    rw [show (1 / stdScale m σ) * (Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
          (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4)) =
        (1 / stdScale m σ) * (1 / Real.sqrt (2 * Real.pi)) *
          (Real.exp (-y ^ 2 / 2) * (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) *
            (3 - 6 * y ^ 2 + y ^ 4))) by ring,
      abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / stdScale m σ),
      abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi))]
    have hpi1 : (1 / Real.sqrt (2 * Real.pi) : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt2pi (by positivity)
    calc (1 / stdScale m σ) * (1 / Real.sqrt (2 * Real.pi)) *
          |Real.exp (-y ^ 2 / 2) * (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) *
            (3 - 6 * y ^ 2 + y ^ 4))|
        ≤ (1 / Real.sqrt (cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ))) * 1 *
            (1 + cumulantRatio 4 σ / 24 * 23) := by gcongr
      _ = _ := by rw [mul_one]
  have hp_le : μpi.real {x : Fin m → ℤ | (∑ i : Fin m, (x i : ℝ)) / stdScale m σ = y} ≤ 1 :=
    measureReal_le_one
  have hp_nn : 0 ≤ μpi.real {x : Fin m → ℤ | (∑ i : Fin m, (x i : ℝ)) / stdScale m σ = y} :=
    measureReal_nonneg
  rw [edgeworthRemainder_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ hdiv_le)
  rwa [abs_of_nonneg hp_nn]

private lemma integrableOn_edgeworth_order_int1 (σ : ℝ) :
    IntegrableOn (fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 4) * (1 + cumulantRatio 4 σ * ζ ^ 4 / 24))
      (Ioi 0) := by
  have h0 : IntegrableOn (fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 4)) (Ioi 0) :=
    ((integrable_abs_pow_mul_exp_neg_mul_sq (1 / 4) (by norm_num) 0).congr
      (Eventually.of_forall fun ζ ↦ by
        simp only [pow_zero, one_mul, show -(1 / 4 : ℝ) * ζ ^ 2 = -ζ ^ 2 / 4 by ring])).integrableOn
  have h4 : IntegrableOn (fun ζ : ℝ ↦ ζ ^ 4 * Real.exp (-ζ ^ 2 / 4)) (Ioi 0) :=
    ((integrable_abs_pow_mul_exp_neg_mul_sq (1 / 4) (by norm_num) 4).congr
      (Eventually.of_forall fun ζ ↦ by
        dsimp only
        rw [show (4 : ℕ) = 2 * 2 from rfl, abs_pow_two_mul_local ζ 2,
          show -(1 / 4 : ℝ) * ζ ^ 2 = -ζ ^ 2 / 4 by ring])).integrableOn
  exact (h0.add (h4.const_mul (cumulantRatio 4 σ / 24))).congr_fun
    (fun ζ _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

private lemma integrableOn_edgeworth_order_int2 :
    IntegrableOn (fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 2) * (1 + ζ ^ 36)) (Ioi 0) := by
  have h0 : IntegrableOn (fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 2)) (Ioi 0) :=
    ((integrable_abs_pow_mul_exp_neg_mul_sq (1 / 2) (by norm_num) 0).congr
      (Eventually.of_forall fun ζ ↦ by
        simp only [pow_zero, one_mul, show -(1 / 2 : ℝ) * ζ ^ 2 = -ζ ^ 2 / 2 by ring])).integrableOn
  have h36 : IntegrableOn (fun ζ : ℝ ↦ ζ ^ 36 * Real.exp (-ζ ^ 2 / 2)) (Ioi 0) :=
    ((integrable_abs_pow_mul_exp_neg_mul_sq (1 / 2) (by norm_num) 36).congr
      (Eventually.of_forall fun ζ ↦ by
        dsimp only
        rw [show (36 : ℕ) = 2 * 18 from rfl, abs_pow_two_mul_local ζ 18,
          show -(1 / 2 : ℝ) * ζ ^ 2 = -ζ ^ 2 / 2 by ring])).integrableOn
  exact (h0.add h36).congr_fun (fun ζ _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

private lemma edgeworth_order_T1 {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    (m : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2
        (discreteGaussianMeasure 0 σ) ^ (1 / 2 : ℝ))) *
        ∫ ζ in Ioi (2 * Real.sqrt (Real.log m)),
          Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) ≤
      (1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2
          (discreteGaussianMeasure 0 σ) ^ (1 / 2 : ℝ)) *
        ∫ ζ in Ioi (0 : ℝ),
          Real.exp (-ζ ^ 2 / 4) * (1 + cumulantRatio 4 σ * ζ ^ 4 / 24)) /
        (m : ℝ) ^ ((3 : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hκ2_pos := cumulant_two_discreteGaussian_pos hσ
  have hlam4_pos := cumulantRatio_four_pos hσ
  set pre : ℝ := 1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2
    (discreteGaussianMeasure 0 σ) ^ (1 / 2 : ℝ))
  set I1 : ℝ := ∫ ζ in Ioi (0 : ℝ), Real.exp (-ζ ^ 2 / 4) * (1 + cumulantRatio 4 σ * ζ ^ 4 / 24)
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioi fun ζ _ ↦ by positivity
  have hint_lhs : IntegrableOn (fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 2) *
      (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) (Ioi (2 * Real.sqrt (Real.log m))) :=
    (integrable_edgeworth_tail m σ).integrableOn
  have hint_rhs : IntegrableOn (fun ζ : ℝ ↦ (m : ℝ)⁻¹ *
      (Real.exp (-ζ ^ 2 / 4) * (1 + cumulantRatio 4 σ * ζ ^ 4 / 24)))
      (Ioi (2 * Real.sqrt (Real.log m))) :=
    ((integrableOn_edgeworth_order_int1 σ).mono_set
      (Ioi_subset_Ioi (by positivity))).const_mul _
  have hmono : ∫ ζ in Ioi (2 * Real.sqrt (Real.log m)),
        Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) ≤
      (m : ℝ)⁻¹ * I1 := by
    have h1 := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun ζ hζ ↦ by
      have hζ_ge : 2 * Real.sqrt (Real.log m) ≤ ζ := hζ.le
      have hζ2 : 4 * Real.log m ≤ ζ ^ 2 := by
        have hsq : (2 * Real.sqrt (Real.log m)) ^ 2 ≤ ζ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hζ_ge 2
        rw [mul_pow, Real.sq_sqrt hlog_nn] at hsq
        norm_num at hsq
        exact hsq
      have hexp : Real.exp (-ζ ^ 2 / 2) ≤ (m : ℝ)⁻¹ * Real.exp (-ζ ^ 2 / 4) := by
        rw [← Real.exp_log hm_pos, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
        linarith
      have hζ0 : 0 ≤ ζ :=
        (show (0 : ℝ) ≤ 2 * Real.sqrt (Real.log m) by positivity).trans hζ_ge
      have hm_poly : 1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) ≤
          1 + cumulantRatio 4 σ * ζ ^ 4 / 24 := by
        have hdiv : cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) ≤
            cumulantRatio 4 σ * ζ ^ 4 / 24 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [hm1])
        linarith
      calc Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))
          ≤ ((m : ℝ)⁻¹ * Real.exp (-ζ ^ 2 / 4)) *
              (1 + cumulantRatio 4 σ * ζ ^ 4 / 24) := by gcongr
        _ = (m : ℝ)⁻¹ * (Real.exp (-ζ ^ 2 / 4) * (1 + cumulantRatio 4 σ * ζ ^ 4 / 24)) :=
            by ring
    rw [integral_const_mul] at h1
    have hset : ∫ ζ in Ioi (2 * Real.sqrt (Real.log m)),
        Real.exp (-ζ ^ 2 / 4) * (1 + cumulantRatio 4 σ * ζ ^ 4 / 24) ≤ I1 :=
      setIntegral_mono_set (integrableOn_edgeworth_order_int1 σ)
        (Eventually.of_forall fun ζ ↦ by positivity)
        (Eventually.of_forall (Ioi_subset_Ioi (by positivity)))
    exact h1.trans (mul_le_mul_of_nonneg_left hset (by positivity))
  have hpow_eq : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ)⁻¹ = ((m : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos, ← Real.rpow_neg hm_pos.le]
    norm_num
  have hpre_nn : 0 ≤ pre := by dsimp only [pre]; positivity
  calc (m : ℝ) ^ (-(1 / 2 : ℝ)) * pre *
        ∫ ζ in Ioi (2 * Real.sqrt (Real.log m)),
          Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))
      ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * pre * ((m : ℝ)⁻¹ * I1) := by gcongr
    _ = pre * I1 * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ)⁻¹) := by ring
    _ = (pre * I1) / (m : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [hpow_eq]; exact (div_eq_mul_inv _ _).symm

private lemma edgeworth_order_T2 {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (hUm_le : edgeworthUpperUm m σ 2 ≤ 1 / 2) :
    let W₀ : ℝ := 64 * absMomentRatio 4 σ / 24 + 512 * absMomentRatio 6 σ / 720 +
      2 * (absMomentRatio 4 σ * 64 / 4 + absMomentRatio 6 σ * 512 / 24 +
        absMomentRatio 8 σ * 4096 / 320 + absMomentRatio 10 σ * 32768 / 8640 +
        absMomentRatio 12 σ * 262144 / 518400)
    let CU : ℝ := absMomentRatio 4 σ / 4 + absMomentRatio 6 σ / 24 + absMomentRatio 8 σ / 320 +
      absMomentRatio 10 σ / 8640 + absMomentRatio 12 σ / 518400
    let C5 : ℝ := 5 / 8 + absMomentRatio 6 σ / 720 + 4 * (absMomentRatio 6 σ / 48 +
      absMomentRatio 8 σ / 640 + absMomentRatio 10 σ / 17280 + absMomentRatio 12 σ / 1036800)
    let CB : ℝ := absMomentRatio 4 σ / 24 + absMomentRatio 6 σ / 720 + 2 * CU
    let Ctot : ℝ := 2 * C5 + 2 * CB ^ 2 + (4 / 3) * Real.exp W₀ * CB ^ 3
    (m : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2
        (discreteGaussianMeasure 0 σ) ^ (1 / 2 : ℝ))) *
        ∫ ζ in (0 : ℝ)..(2 * Real.sqrt (Real.log m)), Real.exp (-ζ ^ 2 / 2) *
          (edgeworthLambda5' m σ 2 ζ + edgeworthLambda6' m σ 2 ζ + edgeworthLambda7' m σ 2 ζ) ≤
      ((1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2
          (discreteGaussianMeasure 0 σ) ^ (1 / 2 : ℝ))) * Ctot *
        ∫ ζ in Ioi (0 : ℝ), Real.exp (-ζ ^ 2 / 2) * (1 + ζ ^ 36)) /
        (m : ℝ) ^ ((3 : ℝ) / 2) := by
  intro W₀ CU C5 CB Ctot
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hκ2_pos := cumulant_two_discreteGaussian_pos hσ
  have hk4_nn := absMomentRatio_nonneg 4 σ
  have hk6_nn := absMomentRatio_nonneg 6 σ
  have hk8_nn := absMomentRatio_nonneg 8 σ
  have hk10_nn := absMomentRatio_nonneg 10 σ
  have hk12_nn := absMomentRatio_nonneg 12 σ
  set pre : ℝ := 1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2
    (discreteGaussianMeasure 0 σ) ^ (1 / 2 : ℝ))
  have hpre_nn : 0 ≤ pre := by dsimp only [pre]; positivity
  set I2 : ℝ := ∫ ζ in Ioi (0 : ℝ), Real.exp (-ζ ^ 2 / 2) * (1 + ζ ^ 36)
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioi fun ζ _ ↦ by positivity
  have hCtot_nn : 0 ≤ Ctot := by dsimp only [Ctot, C5, CB, CU]; positivity
  have h1m_ne : 1 - edgeworthUpperUm m σ 2 ≠ 0 := by linarith
  have hden_le : 1 / (1 - edgeworthUpperUm m σ 2) ^ 2 ≤ 4 := by
    have h1m : (1 / 2 : ℝ) ≤ 1 - edgeworthUpperUm m σ 2 := by linarith
    have hpos : (1 / 4 : ℝ) ≤ (1 - edgeworthUpperUm m σ 2) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hWtop_le : 2 ^ 4 * absMomentRatio 4 σ / 24 * (Real.log m ^ 2 / (m : ℝ)) +
      2 ^ 6 * absMomentRatio 6 σ / 720 * (Real.log m ^ 3 / (m : ℝ) ^ 2) +
      edgeworthUm m σ (2 * Real.sqrt (Real.log m)) /
        (2 * (1 - edgeworthUpperUm m σ 2) ^ 2) ≤ W₀ := by
    have hl2 := log_pow_div_pow_sub_one_le hm (p := 2) (by decide)
    have hl3 := log_pow_div_pow_sub_one_le hm (p := 3) (by decide)
    have hl4 := log_pow_div_pow_sub_one_le hm (p := 4) (by decide)
    have hl5 := log_pow_div_pow_sub_one_le hm (p := 5) (by decide)
    have hl6 := log_pow_div_pow_sub_one_le hm (p := 6) (by decide)
    simp only [show 2 - 1 = 1 from rfl, pow_one, show 3 - 1 = 2 from rfl,
      show 4 - 1 = 3 from rfl] at hl2 hl3 hl4
    simp only [show 5 - 1 = 4 from rfl, show 6 - 1 = 5 from rfl] at hl5 hl6
    norm_num at hl2 hl3 hl4 hl5 hl6
    have hUm_top : edgeworthUm m σ (2 * Real.sqrt (Real.log m)) ≤
        absMomentRatio 4 σ * 64 / 4 + absMomentRatio 6 σ * 512 / 24 +
          absMomentRatio 8 σ * 4096 / 320 + absMomentRatio 10 σ * 32768 / 8640 +
          absMomentRatio 12 σ * 262144 / 518400 := by
      rw [edgeworthUm_apply,
        show (2 * Real.sqrt (Real.log m)) ^ 4 = 16 * Real.log m ^ 2 by
          rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num,
            show Real.sqrt (Real.log m) ^ 4 = (Real.sqrt (Real.log m) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hlog_nn],
        show (2 * Real.sqrt (Real.log m)) ^ 6 = 64 * Real.log m ^ 3 by
          rw [mul_pow, show (2 : ℝ) ^ 6 = 64 by norm_num,
            show Real.sqrt (Real.log m) ^ 6 = (Real.sqrt (Real.log m) ^ 2) ^ 3 by ring,
            Real.sq_sqrt hlog_nn],
        show (2 * Real.sqrt (Real.log m)) ^ 8 = 256 * Real.log m ^ 4 by
          rw [mul_pow, show (2 : ℝ) ^ 8 = 256 by norm_num,
            show Real.sqrt (Real.log m) ^ 8 = (Real.sqrt (Real.log m) ^ 2) ^ 4 by ring,
            Real.sq_sqrt hlog_nn],
        show (2 * Real.sqrt (Real.log m)) ^ 10 = 1024 * Real.log m ^ 5 by
          rw [mul_pow, show (2 : ℝ) ^ 10 = 1024 by norm_num,
            show Real.sqrt (Real.log m) ^ 10 = (Real.sqrt (Real.log m) ^ 2) ^ 5 by ring,
            Real.sq_sqrt hlog_nn],
        show (2 * Real.sqrt (Real.log m)) ^ 12 = 4096 * Real.log m ^ 6 by
          rw [mul_pow, show (2 : ℝ) ^ 12 = 4096 by norm_num,
            show Real.sqrt (Real.log m) ^ 12 = (Real.sqrt (Real.log m) ^ 2) ^ 6 by ring,
            Real.sq_sqrt hlog_nn]]
      calc _ = absMomentRatio 4 σ * (Real.log m ^ 2 / (m : ℝ)) * 16 / 4 +
              absMomentRatio 6 σ * (Real.log m ^ 3 / (m : ℝ) ^ 2) * 64 / 24 +
              absMomentRatio 8 σ * (Real.log m ^ 4 / (m : ℝ) ^ 3) * 256 / 320 +
              absMomentRatio 10 σ * (Real.log m ^ 5 / (m : ℝ) ^ 4) * 1024 / 8640 +
              absMomentRatio 12 σ * (Real.log m ^ 6 / (m : ℝ) ^ 5) * 4096 / 518400 := by ring
        _ ≤ absMomentRatio 4 σ * 4 * 16 / 4 +
              absMomentRatio 6 σ * 8 * 64 / 24 +
              absMomentRatio 8 σ * 16 * 256 / 320 +
              absMomentRatio 10 σ * 32 * 1024 / 8640 +
              absMomentRatio 12 σ * 64 * 4096 / 518400 := by gcongr
        _ = _ := by ring
    have hUm_nn : 0 ≤ edgeworthUm m σ (2 * Real.sqrt (Real.log m)) := by
      rw [edgeworthUm_apply]; positivity
    have hdiv_le : edgeworthUm m σ (2 * Real.sqrt (Real.log m)) /
        (2 * (1 - edgeworthUpperUm m σ 2) ^ 2) ≤
        2 * edgeworthUm m σ (2 * Real.sqrt (Real.log m)) := by
      have h1 := mul_le_mul_of_nonneg_left hden_le hUm_nn
      calc edgeworthUm m σ (2 * Real.sqrt (Real.log m)) /
            (2 * (1 - edgeworthUpperUm m σ 2) ^ 2)
          = (edgeworthUm m σ (2 * Real.sqrt (Real.log m)) *
              (1 / (1 - edgeworthUpperUm m σ 2) ^ 2)) / 2 := by field_simp [h1m_ne]
        _ ≤ (edgeworthUm m σ (2 * Real.sqrt (Real.log m)) * 4) / 2 := by gcongr
        _ = 2 * edgeworthUm m σ (2 * Real.sqrt (Real.log m)) := by ring
    have ha : 2 ^ 4 * absMomentRatio 4 σ / 24 * (Real.log m ^ 2 / (m : ℝ)) ≤
        64 * absMomentRatio 4 σ / 24 := by
      rw [show (2 : ℝ) ^ 4 = 16 by norm_num]
      calc 16 * absMomentRatio 4 σ / 24 * (Real.log m ^ 2 / (m : ℝ))
          ≤ 16 * absMomentRatio 4 σ / 24 * 4 := by gcongr
        _ = 64 * absMomentRatio 4 σ / 24 := by ring
    have hb : 2 ^ 6 * absMomentRatio 6 σ / 720 * (Real.log m ^ 3 / (m : ℝ) ^ 2) ≤
        512 * absMomentRatio 6 σ / 720 := by
      rw [show (2 : ℝ) ^ 6 = 64 by norm_num]
      calc 64 * absMomentRatio 6 σ / 720 * (Real.log m ^ 3 / (m : ℝ) ^ 2)
          ≤ 64 * absMomentRatio 6 σ / 720 * 8 := by gcongr
        _ = 512 * absMomentRatio 6 σ / 720 := by ring
    calc 2 ^ 4 * absMomentRatio 4 σ / 24 * (Real.log m ^ 2 / (m : ℝ)) +
          2 ^ 6 * absMomentRatio 6 σ / 720 * (Real.log m ^ 3 / (m : ℝ) ^ 2) +
          edgeworthUm m σ (2 * Real.sqrt (Real.log m)) /
            (2 * (1 - edgeworthUpperUm m σ 2) ^ 2)
        ≤ 64 * absMomentRatio 4 σ / 24 + 512 * absMomentRatio 6 σ / 720 +
            2 * (absMomentRatio 4 σ * 64 / 4 + absMomentRatio 6 σ * 512 / 24 +
              absMomentRatio 8 σ * 4096 / 320 + absMomentRatio 10 σ * 32768 / 8640 +
              absMomentRatio 12 σ * 262144 / 518400) :=
          add_le_add (add_le_add ha hb)
            (hdiv_le.trans (mul_le_mul_of_nonneg_left hUm_top (by norm_num)))
      _ = W₀ := by dsimp only [W₀]
  have hpt_bound : ∀ ζ : ℝ, 0 ≤ ζ →
      edgeworthLambda5' m σ 2 ζ + edgeworthLambda6' m σ 2 ζ + edgeworthLambda7' m σ 2 ζ ≤
        (Ctot / (m : ℝ)) * (1 + ζ ^ 36) := by
    intro ζ hζ
    have hpow12 : ∀ {d : ℕ}, d ≤ 12 → ζ ^ d ≤ 1 + ζ ^ 12 := fun {d} hd ↦ by
      rcases le_or_gt ζ 1 with h1 | h1
      · exact (pow_le_one₀ hζ h1).trans (by linarith [pow_nonneg hζ 12])
      · exact (pow_le_pow_right₀ h1.le hd).trans (by linarith)
    have hpow36 : ∀ {d : ℕ}, d ≤ 36 → ζ ^ d ≤ 1 + ζ ^ 36 := fun {d} hd ↦ by
      rcases le_or_gt ζ 1 with h1 | h1
      · exact (pow_le_one₀ hζ h1).trans (by linarith [pow_nonneg hζ 36])
      · exact (pow_le_pow_right₀ h1.le hd).trans (by linarith)
    have hm_inv_pow : ∀ {p : ℕ}, 1 ≤ p → 1 / (m : ℝ) ^ p ≤ 1 / (m : ℝ) := fun {p} hp ↦
      one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1 (by omega))
    have hUm_le' : edgeworthUm m σ ζ ≤ (CU / (m : ℝ)) * (1 + ζ ^ 12) := by
      rw [edgeworthUm_apply]
      have hm2 := hm_inv_pow (p := 2) (by decide)
      have hm3 := hm_inv_pow (p := 3) (by decide)
      have hm4 := hm_inv_pow (p := 4) (by decide)
      have hm5 := hm_inv_pow (p := 5) (by decide)
      have hz4 := hpow12 (d := 4) (by decide)
      have hz6 := hpow12 (d := 6) (by decide)
      have hz8 := hpow12 (d := 8) (by decide)
      have hz10 := hpow12 (d := 10) (by decide)
      have hz12 := hpow12 (d := 12) (by decide)
      calc absMomentRatio 4 σ * ζ ^ 4 / (4 * (m : ℝ)) +
            absMomentRatio 6 σ * ζ ^ 6 / (24 * (m : ℝ) ^ 2) +
            absMomentRatio 8 σ * ζ ^ 8 / (320 * (m : ℝ) ^ 3) +
            absMomentRatio 10 σ * ζ ^ 10 / (8640 * (m : ℝ) ^ 4) +
            absMomentRatio 12 σ * ζ ^ 12 / (518400 * (m : ℝ) ^ 5)
          = absMomentRatio 4 σ / 4 * (1 / (m : ℝ)) * ζ ^ 4 +
              absMomentRatio 6 σ / 24 * (1 / (m : ℝ) ^ 2) * ζ ^ 6 +
              absMomentRatio 8 σ / 320 * (1 / (m : ℝ) ^ 3) * ζ ^ 8 +
              absMomentRatio 10 σ / 8640 * (1 / (m : ℝ) ^ 4) * ζ ^ 10 +
              absMomentRatio 12 σ / 518400 * (1 / (m : ℝ) ^ 5) * ζ ^ 12 := by ring
        _ ≤ absMomentRatio 4 σ / 4 * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
              absMomentRatio 6 σ / 24 * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
              absMomentRatio 8 σ / 320 * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
              absMomentRatio 10 σ / 8640 * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
              absMomentRatio 12 σ / 518400 * (1 / (m : ℝ)) * (1 + ζ ^ 12) := by gcongr
        _ = (CU / (m : ℝ)) * (1 + ζ ^ 12) := by dsimp only [CU]; ring
    have hUm_nn : 0 ≤ edgeworthUm m σ ζ := by rw [edgeworthUm_apply]; positivity
    let B : ℝ := absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) +
      absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2) +
      edgeworthUm m σ ζ / (2 * (1 - edgeworthUpperUm m σ 2) ^ 2)
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hB_le : B ≤ (CB / (m : ℝ)) * (1 + ζ ^ 12) := by
      have hm2 := hm_inv_pow (p := 2) (by decide)
      have hz4 := hpow12 (d := 4) (by decide)
      have hz6 := hpow12 (d := 6) (by decide)
      have hdiv_Um : edgeworthUm m σ ζ / (2 * (1 - edgeworthUpperUm m σ 2) ^ 2) ≤
          2 * edgeworthUm m σ ζ := by
        have h1 := mul_le_mul_of_nonneg_left hden_le hUm_nn
        calc edgeworthUm m σ ζ / (2 * (1 - edgeworthUpperUm m σ 2) ^ 2)
            = (edgeworthUm m σ ζ * (1 / (1 - edgeworthUpperUm m σ 2) ^ 2)) / 2 := by
                field_simp [h1m_ne]
          _ ≤ (edgeworthUm m σ ζ * 4) / 2 := by gcongr
          _ = 2 * edgeworthUm m σ ζ := by ring
      dsimp only [B]
      calc absMomentRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)) +
            absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2) +
            edgeworthUm m σ ζ / (2 * (1 - edgeworthUpperUm m σ 2) ^ 2)
          = absMomentRatio 4 σ / 24 * (1 / (m : ℝ)) * ζ ^ 4 +
              absMomentRatio 6 σ / 720 * (1 / (m : ℝ) ^ 2) * ζ ^ 6 +
              edgeworthUm m σ ζ / (2 * (1 - edgeworthUpperUm m σ 2) ^ 2) := by ring
        _ ≤ absMomentRatio 4 σ / 24 * (1 / (m : ℝ)) * ζ ^ 4 +
              absMomentRatio 6 σ / 720 * (1 / (m : ℝ) ^ 2) * ζ ^ 6 +
              2 * ((CU / (m : ℝ)) * (1 + ζ ^ 12)) := by
              gcongr; exact hdiv_Um.trans (mul_le_mul_of_nonneg_left hUm_le' (by norm_num))
        _ ≤ absMomentRatio 4 σ / 24 * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
              absMomentRatio 6 σ / 720 * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
              2 * ((CU / (m : ℝ)) * (1 + ζ ^ 12)) := by gcongr
        _ = (CB / (m : ℝ)) * (1 + ζ ^ 12) := by dsimp only [CB]; ring
    have h5_le : edgeworthLambda5' m σ 2 ζ ≤ (2 * C5 / (m : ℝ)) * (1 + ζ ^ 36) := by
      have hm2 := hm_inv_pow (p := 2) (by decide)
      have hm3 := hm_inv_pow (p := 3) (by decide)
      have hm4 := hm_inv_pow (p := 4) (by decide)
      have hm5 := hm_inv_pow (p := 5) (by decide)
      have hz4 := hpow12 (d := 4) (by decide)
      have hz6 := hpow12 (d := 6) (by decide)
      have hz8 := hpow12 (d := 8) (by decide)
      have hz10 := hpow12 (d := 10) (by decide)
      have hz12 := hpow12 (d := 12) (by decide)
      have hstep1 : edgeworthLambda5' m σ 2 ζ ≤ (C5 / (m : ℝ)) * (1 + ζ ^ 12) := by
        rw [edgeworthLambda5'_apply]
        have htail_nn : 0 ≤ absMomentRatio 6 σ * ζ ^ 6 / (48 * (m : ℝ) ^ 2) +
            absMomentRatio 8 σ * ζ ^ 8 / (640 * (m : ℝ) ^ 3) +
            absMomentRatio 10 σ * ζ ^ 10 / (17280 * (m : ℝ) ^ 4) +
            absMomentRatio 12 σ * ζ ^ 12 / (1036800 * (m : ℝ) ^ 5) := by positivity
        calc ζ ^ 4 / (8 * (m : ℝ)) * (1 / (1 - edgeworthUpperUm m σ 2) ^ 2 + 1) +
              absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2) +
              (1 / (1 - edgeworthUpperUm m σ 2) ^ 2) * _
            ≤ ζ ^ 4 / (8 * (m : ℝ)) * (4 + 1) +
                absMomentRatio 6 σ * ζ ^ 6 / (720 * (m : ℝ) ^ 2) + 4 * _ := by gcongr
          _ = (5 / 8 : ℝ) * (1 / (m : ℝ)) * ζ ^ 4 +
                absMomentRatio 6 σ / 720 * (1 / (m : ℝ) ^ 2) * ζ ^ 6 +
                4 * (absMomentRatio 6 σ / 48 * (1 / (m : ℝ) ^ 2) * ζ ^ 6 +
                  absMomentRatio 8 σ / 640 * (1 / (m : ℝ) ^ 3) * ζ ^ 8 +
                  absMomentRatio 10 σ / 17280 * (1 / (m : ℝ) ^ 4) * ζ ^ 10 +
                  absMomentRatio 12 σ / 1036800 * (1 / (m : ℝ) ^ 5) * ζ ^ 12) := by ring
          _ ≤ (5 / 8 : ℝ) * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
                absMomentRatio 6 σ / 720 * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
                4 * (absMomentRatio 6 σ / 48 * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
                  absMomentRatio 8 σ / 640 * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
                  absMomentRatio 10 σ / 17280 * (1 / (m : ℝ)) * (1 + ζ ^ 12) +
                  absMomentRatio 12 σ / 1036800 * (1 / (m : ℝ)) * (1 + ζ ^ 12)) := by gcongr
          _ = (C5 / (m : ℝ)) * (1 + ζ ^ 12) := by dsimp only [C5]; ring
      have hC5_nn : 0 ≤ C5 / (m : ℝ) := by dsimp only [C5]; positivity
      have h12_36 : 1 + ζ ^ 12 ≤ 2 * (1 + ζ ^ 36) := by
        have := hpow36 (d := 12) (by decide); linarith [pow_nonneg hζ 36]
      calc edgeworthLambda5' m σ 2 ζ ≤ (C5 / (m : ℝ)) * (1 + ζ ^ 12) := hstep1
        _ ≤ (C5 / (m : ℝ)) * (2 * (1 + ζ ^ 36)) := by gcongr
        _ = (2 * C5 / (m : ℝ)) * (1 + ζ ^ 36) := by ring
    have hsq12 : (1 + ζ ^ 12) ^ 2 ≤ 4 * (1 + ζ ^ 36) := by
      have h12 := hpow36 (d := 12) (by decide)
      have h24 := hpow36 (d := 24) (by decide)
      rw [add_sq, show (ζ ^ 12) ^ 2 = ζ ^ 24 by ring]; linarith [pow_nonneg hζ 36]
    have hcb12 : (1 + ζ ^ 12) ^ 3 ≤ 8 * (1 + ζ ^ 36) := by
      have h12 := hpow36 (d := 12) (by decide)
      have h24 := hpow36 (d := 24) (by decide)
      calc (1 + ζ ^ 12) ^ 3 = 1 + 3 * ζ ^ 12 + 3 * ζ ^ 24 + ζ ^ 36 := by ring
        _ ≤ 1 + 3 * (1 + ζ ^ 36) + 3 * (1 + ζ ^ 36) + ζ ^ 36 := by gcongr
        _ ≤ 8 * (1 + ζ ^ 36) := by linarith [pow_nonneg hζ 36]
    have hCB_nn : 0 ≤ CB := by dsimp only [CB, CU]; positivity
    have h6_le : edgeworthLambda6' m σ 2 ζ ≤ (2 * CB ^ 2 / (m : ℝ)) * (1 + ζ ^ 36) := by
      rw [edgeworthLambda6'_apply]
      change (1 / 2) * B ^ 2 ≤ _
      have hm2 := hm_inv_pow (p := 2) (by decide)
      calc (1 / 2) * B ^ 2 ≤ (1 / 2) * ((CB / (m : ℝ)) * (1 + ζ ^ 12)) ^ 2 := by gcongr
        _ = (1 / 2) * CB ^ 2 * (1 / (m : ℝ) ^ 2) * (1 + ζ ^ 12) ^ 2 := by ring
        _ ≤ (1 / 2) * CB ^ 2 * (1 / (m : ℝ)) * (4 * (1 + ζ ^ 36)) := by gcongr
        _ = (2 * CB ^ 2 / (m : ℝ)) * (1 + ζ ^ 36) := by ring
    have h7_le : edgeworthLambda7' m σ 2 ζ ≤
        ((4 / 3) * Real.exp W₀ * CB ^ 3 / (m : ℝ)) * (1 + ζ ^ 36) := by
      rw [edgeworthLambda7'_apply]
      change (1 / 6) * Real.exp _ * B ^ 3 ≤ _
      have hexpW : Real.exp (2 ^ 4 * absMomentRatio 4 σ / 24 * (Real.log m ^ 2 / (m : ℝ)) +
          2 ^ 6 * absMomentRatio 6 σ / 720 * (Real.log m ^ 3 / (m : ℝ) ^ 2) +
          edgeworthUm m σ (2 * Real.sqrt (Real.log m)) /
            (2 * (1 - edgeworthUpperUm m σ 2) ^ 2)) ≤ Real.exp W₀ :=
        Real.exp_le_exp.mpr hWtop_le
      have hm3 := hm_inv_pow (p := 3) (by decide)
      calc (1 / 6) * Real.exp _ * B ^ 3 ≤
            (1 / 6) * Real.exp W₀ * ((CB / (m : ℝ)) * (1 + ζ ^ 12)) ^ 3 := by gcongr
        _ = (1 / 6) * Real.exp W₀ * CB ^ 3 * (1 / (m : ℝ) ^ 3) * (1 + ζ ^ 12) ^ 3 := by ring
        _ ≤ (1 / 6) * Real.exp W₀ * CB ^ 3 * (1 / (m : ℝ)) * (8 * (1 + ζ ^ 36)) := by gcongr
        _ = ((4 / 3) * Real.exp W₀ * CB ^ 3 / (m : ℝ)) * (1 + ζ ^ 36) := by ring
    calc edgeworthLambda5' m σ 2 ζ + edgeworthLambda6' m σ 2 ζ + edgeworthLambda7' m σ 2 ζ
        ≤ (2 * C5 / (m : ℝ)) * (1 + ζ ^ 36) + (2 * CB ^ 2 / (m : ℝ)) * (1 + ζ ^ 36) +
            ((4 / 3) * Real.exp W₀ * CB ^ 3 / (m : ℝ)) * (1 + ζ ^ 36) := by linarith
      _ = (Ctot / (m : ℝ)) * (1 + ζ ^ 36) := by dsimp only [Ctot]; ring
  have hcont_lhs : Continuous fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 2) *
      (edgeworthLambda5' m σ 2 ζ + edgeworthLambda6' m σ 2 ζ + edgeworthLambda7' m σ 2 ζ) := by
    simp_rw [edgeworthLambda5'_apply, edgeworthLambda6'_apply, edgeworthLambda7'_apply,
      edgeworthUm_apply]
    fun_prop
  have hcont_rhs : Continuous fun ζ : ℝ ↦
      (Ctot / (m : ℝ)) * (Real.exp (-ζ ^ 2 / 2) * (1 + ζ ^ 36)) := by fun_prop
  have hZ_nn : 0 ≤ 2 * Real.sqrt (Real.log m) := by positivity
  have hint_mono := intervalIntegral.integral_mono_on hZ_nn
    (hcont_lhs.intervalIntegrable (μ := volume) 0 (2 * Real.sqrt (Real.log m)))
    (hcont_rhs.intervalIntegrable (μ := volume) 0 (2 * Real.sqrt (Real.log m)))
    fun ζ hζ ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hpt_bound ζ hζ.1) (Real.exp_pos (-ζ ^ 2 / 2)).le
      linarith
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have hset : ∫ ζ in (0 : ℝ)..(2 * Real.sqrt (Real.log m)),
      Real.exp (-ζ ^ 2 / 2) * (1 + ζ ^ 36) ≤ I2 := by
    rw [intervalIntegral.integral_of_le hZ_nn]
    exact setIntegral_mono_set integrableOn_edgeworth_order_int2
      (Eventually.of_forall fun ζ ↦ by positivity)
      (Eventually.of_forall fun ζ hζ ↦ hζ.1)
  have hpow_eq : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ)⁻¹ = ((m : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos, ← Real.rpow_neg hm_pos.le]
    norm_num
  calc (m : ℝ) ^ (-(1 / 2 : ℝ)) * pre * ∫ ζ in (0 : ℝ)..(2 * Real.sqrt (Real.log m)),
          Real.exp (-ζ ^ 2 / 2) * (edgeworthLambda5' m σ 2 ζ + edgeworthLambda6' m σ 2 ζ +
            edgeworthLambda7' m σ 2 ζ)
      ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * pre * ((Ctot / (m : ℝ)) * I2) := by
          gcongr; exact hint_mono.trans (mul_le_mul_of_nonneg_left hset (by positivity))
    _ = pre * Ctot * I2 * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ)⁻¹) := by ring
    _ = pre * Ctot * I2 / (m : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [hpow_eq]; exact (div_eq_mul_inv _ _).symm

/-- **Asymptotic $O(m^{-3/2})$ Edgeworth error rate (`thm:edgeworth`, `eqn:edgeworth_order`)**: for
every $\sigma > 0$, there exists a constant $C > 0$ depending only on $\sigma$ such that for all
$m \ge 1$, $\sup_{y \in \mathbb{Z}/B_m} R_m(y) \le C / m^{3/2}$. -/
theorem thm_edgeworth_order {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m →
      (∀ k : ℤ, edgeworthRemainder m σ ((k : ℝ) / stdScale m σ) ≤ C / (m : ℝ) ^ ((3 : ℝ) / 2)) ∧
      sSup (Set.range fun k : ℤ ↦ edgeworthRemainder m σ ((k : ℝ) / stdScale m σ)) ≤
        C / (m : ℝ) ^ ((3 : ℝ) / 2) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have hκ2_pos := cumulant_two_discreteGaussian_pos hσ
  have hlam4_pos := cumulantRatio_four_pos hσ
  let A_Um : ℝ := 2 + 16 * (absMomentRatio 4 σ / 24) + 64 * (absMomentRatio 6 σ / 720)
  have hA_Um_pos : 0 < A_Um := by
    have hk4 := absMomentRatio_nonneg 4 σ
    have hk6 := absMomentRatio_nonneg 6 σ
    dsimp only [A_Um]; positivity
  let δ : ℝ := min 1 (1 / (2 * A_Um))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  let M1 : ℕ := Nat.ceil (4 / δ ^ 2) + 1
  let M2 : ℕ := Nat.ceil (64 / (Real.pi ^ 2 * cumulant (Int.cast : ℤ → ℝ) 2
    (discreteGaussianMeasure 0 σ)) ^ 2) + 1
  let M₀ : ℕ := max 2 (max M1 M2)
  have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := by
    have h2 : 2 ≤ M₀ := le_max_left _ _
    exact_mod_cast (show 0 < M₀ by omega)
  let pre : ℝ := 1 / (Real.pi * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^
    (1 / 2 : ℝ))
  let I1 : ℝ := ∫ ζ in Ioi (0 : ℝ), Real.exp (-ζ ^ 2 / 4) * (1 + cumulantRatio 4 σ * ζ ^ 4 / 24)
  let C1 : ℝ := pre * I1
  let W₀ : ℝ := 64 * absMomentRatio 4 σ / 24 + 512 * absMomentRatio 6 σ / 720 +
    2 * (absMomentRatio 4 σ * 64 / 4 + absMomentRatio 6 σ * 512 / 24 +
      absMomentRatio 8 σ * 4096 / 320 + absMomentRatio 10 σ * 32768 / 8640 +
      absMomentRatio 12 σ * 262144 / 518400)
  let CU : ℝ := absMomentRatio 4 σ / 4 + absMomentRatio 6 σ / 24 + absMomentRatio 8 σ / 320 +
    absMomentRatio 10 σ / 8640 + absMomentRatio 12 σ / 518400
  let C5 : ℝ := 5 / 8 + absMomentRatio 6 σ / 720 + 4 * (absMomentRatio 6 σ / 48 +
    absMomentRatio 8 σ / 640 + absMomentRatio 10 σ / 17280 + absMomentRatio 12 σ / 1036800)
  let CB : ℝ := absMomentRatio 4 σ / 24 + absMomentRatio 6 σ / 720 + 2 * CU
  let Ctot : ℝ := 2 * C5 + 2 * CB ^ 2 + (4 / 3) * Real.exp W₀ * CB ^ 3
  let I2 : ℝ := ∫ ζ in Ioi (0 : ℝ), Real.exp (-ζ ^ 2 / 2) * (1 + ζ ^ 36)
  let C2 : ℝ := pre * Ctot * I2
  let C3 : ℝ := Real.exp (((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * 8 *
    absMomentRatio 3 σ * 6)
  let A₀ : ℝ := 1 + (1 / Real.sqrt (cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ))) *
    (1 + cumulantRatio 4 σ / 24 * 23)
  have hA0_pos : 0 < A₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by positivity) (add_nonneg zero_le_one (by linarith)))
  let C : ℝ := max (A₀ * (M₀ : ℝ) ^ ((3 : ℝ) / 2)) (C1 + C2 + C3)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (mul_pos hA0_pos (Real.rpow_pos_of_pos hM0_pos _)) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {m} hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h_all : ∀ k : ℤ,
      edgeworthRemainder m σ ((k : ℝ) / stdScale m σ) ≤ C / (m : ℝ) ^ ((3 : ℝ) / 2) := by
    rcases lt_or_ge m M₀ with hm_lt | hm_ge
    · intro k
      have hm_le : (m : ℝ) ^ ((3 : ℝ) / 2) ≤ (M₀ : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hm_lt.le) (by norm_num)
      have h1 := edgeworthRemainder_small_m_le hm hσ k
      have h2 : A₀ ≤ (A₀ * (M₀ : ℝ) ^ ((3 : ℝ) / 2)) / (m : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hm_pos _)]
        exact mul_le_mul_of_nonneg_left hm_le hA0_pos.le
      exact h1.trans (h2.trans (div_le_div_of_nonneg_right (le_max_left _ _)
        (Real.rpow_pos_of_pos hm_pos _).le))
    · have hm_ge1 : (M1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm_ge)
      have hm_ge2 : (M2 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm_ge)
      have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm1
      have hlog_div_le : Real.log m / (m : ℝ) ≤ δ := by
        have h4 : 4 / δ ^ 2 ≤ (m : ℝ) := by
          push_cast [M1] at hm_ge1
          exact (Nat.le_ceil _).trans (by linarith)
        have hsqrt : 2 ≤ δ * Real.sqrt m := by
          have hsq : (2 : ℝ) ^ 2 ≤ (δ * Real.sqrt m) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hm_pos.le]
            norm_num
            exact (div_le_iff₀' (sq_pos_of_pos hδ_pos)).mp h4
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ * Real.sqrt m)]
          exact Real.sqrt_le_sqrt hsq
        have h1 := log_le_two_sqrt hm
        calc Real.log m / (m : ℝ) ≤ 2 * Real.sqrt m / (m : ℝ) := by gcongr
          _ = 2 * Real.sqrt m / (Real.sqrt m * Real.sqrt m) := by
              rw [Real.mul_self_sqrt hm_pos.le]
          _ = 2 / Real.sqrt m := by field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
          _ ≤ δ := (div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)).mpr hsqrt
      have hUm_le_half : edgeworthUpperUm m σ 2 ≤ 1 / 2 := by
        rw [edgeworthUpperUm_apply]
        have hlog1 : Real.log m / (m : ℝ) ≤ 1 := hlog_div_le.trans hδ_le1
        have hs : 0 ≤ Real.log m / (m : ℝ) := div_nonneg hlog_nn hm_pos.le
        have h2 : (Real.log m / (m : ℝ)) ^ 2 ≤ Real.log m / (m : ℝ) := by
          calc (Real.log m / (m : ℝ)) ^ 2
              = (Real.log m / (m : ℝ)) * (Real.log m / (m : ℝ)) := sq _
            _ ≤ 1 * (Real.log m / (m : ℝ)) := by gcongr
            _ = Real.log m / (m : ℝ) := one_mul _
        have h3 : (Real.log m / (m : ℝ)) ^ 3 ≤ Real.log m / (m : ℝ) := by
          calc (Real.log m / (m : ℝ)) ^ 3
              = (Real.log m / (m : ℝ)) ^ 2 * (Real.log m / (m : ℝ)) := by ring
            _ ≤ (Real.log m / (m : ℝ)) * 1 := by gcongr
            _ = Real.log m / (m : ℝ) := mul_one _
        have hk4 := absMomentRatio_nonneg 4 σ
        have hk6 := absMomentRatio_nonneg 6 σ
        have hsum : 2 ^ 2 * (Real.log m / (2 * (m : ℝ))) +
            2 ^ 4 * (absMomentRatio 4 σ / 24) * (Real.log m / (m : ℝ)) ^ 2 +
            2 ^ 6 * (absMomentRatio 6 σ / 720) * (Real.log m / (m : ℝ)) ^ 3 ≤
            A_Um * (Real.log m / (m : ℝ)) := by
          calc 2 ^ 2 * (Real.log m / (2 * (m : ℝ))) +
                2 ^ 4 * (absMomentRatio 4 σ / 24) * (Real.log m / (m : ℝ)) ^ 2 +
                2 ^ 6 * (absMomentRatio 6 σ / 720) * (Real.log m / (m : ℝ)) ^ 3
              = 2 * (Real.log m / (m : ℝ)) +
                  16 * (absMomentRatio 4 σ / 24) * (Real.log m / (m : ℝ)) ^ 2 +
                  64 * (absMomentRatio 6 σ / 720) * (Real.log m / (m : ℝ)) ^ 3 := by ring
            _ ≤ 2 * (Real.log m / (m : ℝ)) +
                  16 * (absMomentRatio 4 σ / 24) * (Real.log m / (m : ℝ)) +
                  64 * (absMomentRatio 6 σ / 720) * (Real.log m / (m : ℝ)) := by gcongr
            _ = A_Um * (Real.log m / (m : ℝ)) := by dsimp only [A_Um]; ring
        have hAδ : A_Um * δ ≤ 1 / 2 := by
          calc A_Um * δ ≤ A_Um * (1 / (2 * A_Um)) := by gcongr; exact min_le_right _ _
            _ = 1 / 2 := by field_simp [hA_Um_pos.ne']
        calc _ ≤ A_Um * (Real.log m / (m : ℝ)) := hsum
          _ ≤ A_Um * δ := by gcongr
          _ ≤ 1 / 2 := hAδ
      have hUm_lt : edgeworthUpperUm m σ 2 < 1 := hUm_le_half.trans_lt (by norm_num)
      have hcb : 2 * Real.sqrt (Real.log m) ≤ Real.pi * stdScale m σ := by
        have hden_pos : 0 < Real.pi ^ 2 *
            cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) := by positivity
        have h64 : 64 / (Real.pi ^ 2 * cumulant (Int.cast : ℤ → ℝ) 2
            (discreteGaussianMeasure 0 σ)) ^ 2 ≤ (m : ℝ) := by
          push_cast [M2] at hm_ge2
          exact (Nat.le_ceil _).trans (by linarith)
        have hm_sqrt : 8 ≤ Real.pi ^ 2 * cumulant (Int.cast : ℤ → ℝ) 2
            (discreteGaussianMeasure 0 σ) * Real.sqrt m := by
          have hsq : (8 : ℝ) ^ 2 ≤ (Real.pi ^ 2 * cumulant (Int.cast : ℤ → ℝ) 2
              (discreteGaussianMeasure 0 σ) * Real.sqrt m) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hm_pos.le]
            norm_num
            exact (div_le_iff₀' (sq_pos_of_pos hden_pos)).mp h64
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8),
            ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 *
              cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) * Real.sqrt m)]
          exact Real.sqrt_le_sqrt hsq
        have h4log : 4 * Real.log m ≤ (Real.pi * stdScale m σ) ^ 2 := by
          rw [mul_pow, stdScale_apply, Real.sq_sqrt (mul_nonneg hm_pos.le (variance_nonneg _ _)),
            ← cumulant_two_eq_variance (by simp)]
          calc 4 * Real.log m ≤ 8 * Real.sqrt m := by linarith [log_le_two_sqrt hm]
            _ ≤ (Real.pi ^ 2 * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) *
                  Real.sqrt m) * Real.sqrt m :=
                mul_le_mul_of_nonneg_right hm_sqrt (Real.sqrt_nonneg m)
            _ = Real.pi ^ 2 * ((m : ℝ) * cumulant (Int.cast : ℤ → ℝ) 2
                  (discreteGaussianMeasure 0 σ)) := by
                rw [mul_assoc, Real.mul_self_sqrt hm_pos.le]; ring
        have hsq : (2 * Real.sqrt (Real.log m)) ^ 2 ≤ (Real.pi * stdScale m σ) ^ 2 := by
          rwa [mul_pow, Real.sq_sqrt hlog_nn, show (2 : ℝ) ^ 2 = 4 by norm_num]
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (Real.log m)),
          ← Real.sqrt_sq (mul_nonneg Real.pi_pos.le (stdScale_pos hm hσ).le)]
        exact Real.sqrt_le_sqrt hsq
      have hbound := (thm_edgeworth_bound hm hσ (by norm_num) hUm_lt hcb).1
      have hT1 : (m : ℝ) ^ (-(1 / 2 : ℝ)) * pre *
          ∫ ζ in Ioi (2 * Real.sqrt (Real.log m)),
            Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) ≤
          C1 / (m : ℝ) ^ ((3 : ℝ) / 2) := edgeworth_order_T1 hm hσ
      have hT2 : (m : ℝ) ^ (-(1 / 2 : ℝ)) * pre *
          ∫ ζ in (0 : ℝ)..(2 * Real.sqrt (Real.log m)), Real.exp (-ζ ^ 2 / 2) *
            (edgeworthLambda5' m σ 2 ζ + edgeworthLambda6' m σ 2 ζ + edgeworthLambda7' m σ 2 ζ) ≤
          C2 / (m : ℝ) ^ ((3 : ℝ) / 2) := edgeworth_order_T2 hm hσ hUm_le_half
      have hk3 := absMomentRatio_nonneg 3 σ
      have hT3 : Real.exp (-(2 : ℝ) ^ 2 / 2 * Real.log m +
          ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * (2 : ℝ) ^ 3 *
            absMomentRatio 3 σ * ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ))) ≤
          C3 / (m : ℝ) ^ ((3 : ℝ) / 2) := by
        have hB0_pos : 0 < (Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3) := by
          have := shevtsovaB_theta0_pos
          rw [shevtsovaB_theta0] at this
          linarith [show (Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3) =
            ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / theta0 ^ 3) / 2 by ring]
        have hr_le : (Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ) ≤ 6 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
          exact ⟨by norm_num, (log_cube_div_le_27 hm).trans (by norm_num)⟩
        have harg_le : -(2 : ℝ) ^ 2 / 2 * Real.log m +
            ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * (2 : ℝ) ^ 3 *
              absMomentRatio 3 σ * ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ)) ≤
            -(2 : ℝ) * Real.log m + ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) *
              8 * 8 * absMomentRatio 3 σ * 6 := by
          have h1 : -(2 : ℝ) ^ 2 / 2 * Real.log m = -2 * Real.log m := by norm_num
          have h2 : ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * (2 : ℝ) ^ 3 *
              absMomentRatio 3 σ * ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ)) ≤
              ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * 8 *
                absMomentRatio 3 σ * 6 := by
            rw [show (2 : ℝ) ^ 3 = 8 by norm_num]
            gcongr
          linarith
        have hexp_eq : Real.exp (-2 * Real.log m) = (m : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_def_of_pos hm_pos, mul_comm]
        have hm2_le : (m : ℝ) ^ (-2 : ℝ) ≤ (m : ℝ) ^ (-(3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        calc Real.exp (-(2 : ℝ) ^ 2 / 2 * Real.log m +
              ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * (2 : ℝ) ^ 3 *
                absMomentRatio 3 σ * ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ)))
            ≤ Real.exp (-2 * Real.log m +
                ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * 8 *
                  absMomentRatio 3 σ * 6) := Real.exp_le_exp.mpr harg_le
          _ = C3 * Real.exp (-2 * Real.log m) := by
              dsimp only [C3]; rw [← Real.exp_add]; ring_nf
          _ = C3 * (m : ℝ) ^ (-2 : ℝ) := by rw [hexp_eq]
          _ ≤ C3 * (m : ℝ) ^ (-(3 : ℝ) / 2) := by gcongr
          _ = C3 / (m : ℝ) ^ ((3 : ℝ) / 2) := by
              rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hm_pos.le]
              exact (div_eq_mul_inv _ _).symm
      intro k
      refine (hbound k).trans ?_
      rw [edgeworthBound_apply]
      dsimp only [pre] at hT1 hT2
      calc _ ≤ (C1 + C2 + C3) / (m : ℝ) ^ ((3 : ℝ) / 2) := by
            conv_rhs => rw [add_div, add_div]
            exact add_le_add (add_le_add hT1 hT2) hT3
        _ ≤ C / (m : ℝ) ^ ((3 : ℝ) / 2) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hm_pos _).le
  exact ⟨h_all, csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr h_all)⟩

end EdgeworthAsymptoticOrder

end Papers.arxiv_2606_29835
end
