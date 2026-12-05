module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Aurèle Gilles, "Convergence rates for
   pivoted QR and LU", arXiv:2607.26863, https://arxiv.org/abs/2607.26863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Topology.UniformSpace.UniformConvergence
import PaperLib.NumericalAnalysis.Approximation.Joukowsky
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Weighted Chebyshev Expansions on Bernstein Ellipses

Formalization of the Bernstein-ellipse analyticity predicates (Section 3.3) and weighted $\ell^2$
Chebyshev coefficient bounds and series expansions (Appendix B) of Marc Aurèle Gilles,
*Convergence rates for pivoted QR and LU* (`arXiv:2607.26863`).

## Main declarations

* `Papers.arxiv_2607_26863.chebyshevWeight`,
  `Papers.arxiv_2607_26863.analyticSupNormX`, `Papers.arxiv_2607_26863.IsAnalyticBoundedX`,
  `Papers.arxiv_2607_26863.analyticSupNormXY`,
  `Papers.arxiv_2607_26863.IsAnalyticBoundedXY`: Chebyshev weights and Bernstein-ellipse
  analyticity predicates for one-sided and jointly analytic bivariate kernels.
* `Papers.arxiv_2607_26863.abs_eval_T_real_le_one`,
  `Papers.arxiv_2607_26863.complex_mul_star_eq_norm_sq`: uniform Chebyshev bound $|T_n(x)| \le 1$
  on $[-1, 1]$ and complex modulus-squared identity.
* `Papers.arxiv_2607_26863.weighted_chebyshev_univariate`,
  `Papers.arxiv_2607_26863.weighted_chebyshev_bivariate`: weighted $\ell^2$ Chebyshev
  coefficient bounds and absolutely and uniformly convergent expansions on $[-1, 1]$ and
  $[-1, 1]^2$.

## Source correspondence

* `lu.tex`, Section 3.3
  and Appendix B:
  * Definitions (`\eqref{eq:weighted-chebyshev-extension-bound}` and
    `\eqref{eq:weighted-bivariate-chebyshev-extension-bound}`):
    `chebyshevWeight`, `analyticSupNormX`, `IsAnalyticBoundedX`, `analyticSupNormXY`,
    `IsAnalyticBoundedXY`, `abs_eval_T_real_le_one`, `complex_mul_star_eq_norm_sq`.
  * Proposition B.1: `weighted_chebyshev_univariate`,
    `weighted_chebyshev_bivariate`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2607_26863

section Definitions

/-- Chebyshev expansion weight $\eta_0 = 1$ and $\eta_m = 2$ for $m \ge 1$. -/
def chebyshevWeight (m : ℕ) : ℝ := if m = 0 then 1 else 2

/-- Definitional formula for `chebyshevWeight`. -/
theorem chebyshevWeight_def (m : ℕ) : chebyshevWeight m = if m = 0 then 1 else 2 := rfl

/-- Zeroth Chebyshev weight $\eta_0 = 1$. -/
@[simp, grind =] theorem chebyshevWeight_zero : chebyshevWeight 0 = 1 := rfl

/-- Positive-index Chebyshev weight $\eta_{m+1} = 2$. -/
@[simp, grind =] theorem chebyshevWeight_succ (m : ℕ) : chebyshevWeight (m + 1) = 2 := rfl

/-- Nonnegativity of `chebyshevWeight`. -/
theorem chebyshevWeight_nonneg (m : ℕ) : 0 ≤ chebyshevWeight m := by cases m <;> norm_num

/-- Upper bound `chebyshevWeight m ≤ 2`. -/
theorem chebyshevWeight_le_two (m : ℕ) : chebyshevWeight m ≤ 2 := by cases m <;> norm_num

/-- Uniform supremum norm of a family of complex extensions $y \mapsto \widetilde f_y$ over
$[-1, 1] \times \mathcal E_\rho$. -/
noncomputable def analyticSupNormX (fTilde : ℝ → ℂ → ℂ) (ρ : ℝ) : ℝ :=
  sSup {r | ∃ y ∈ Set.Icc (-1 : ℝ) 1, ∃ z ∈ Complex.bernsteinEllipse ρ, r = ‖fTilde y z‖}

/-- Definitional formula for `analyticSupNormX`. -/
theorem analyticSupNormX_def (fTilde : ℝ → ℂ → ℂ) (ρ : ℝ) : analyticSupNormX fTilde ρ =
    sSup {r | ∃ y ∈ Set.Icc (-1 : ℝ) 1, ∃ z ∈ Complex.bernsteinEllipse ρ, r = ‖fTilde y z‖} := rfl

/-- One-sided Bernstein-ellipse analyticity and boundedness predicate for $f : \mathbb{R}^2 \to
\mathbb{R}$: for each $y \in [-1, 1]$, $f(\cdot, y)$ extends to a holomorphic function
$\widetilde f_y$ on $\mathcal E_\rho$ bounded in modulus by $M \ge 0$. -/
def IsAnalyticBoundedX (f : ℝ → ℝ → ℝ) (fTilde : ℝ → ℂ → ℂ) (ρ M : ℝ) : Prop :=
  (∀ y ∈ Set.Icc (-1 : ℝ) 1, DifferentiableOn ℂ (fTilde y) (Complex.bernsteinEllipse ρ)) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, fTilde y (x : ℂ) = (f x y : ℂ)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ z ∈ Complex.bernsteinEllipse ρ, ‖fTilde y z‖ ≤ M) ∧ 0 ≤ M

/-- Definitional formula for `IsAnalyticBoundedX`. -/
theorem isAnalyticBoundedX_def (f : ℝ → ℝ → ℝ) (fTilde : ℝ → ℂ → ℂ) (ρ M : ℝ) :
    IsAnalyticBoundedX f fTilde ρ M =
      ((∀ y ∈ Set.Icc (-1 : ℝ) 1, DifferentiableOn ℂ (fTilde y) (Complex.bernsteinEllipse ρ)) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, fTilde y (x : ℂ) = (f x y : ℂ)) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ z ∈ Complex.bernsteinEllipse ρ, ‖fTilde y z‖ ≤ M) ∧ 0 ≤ M) :=
  rfl

/-- Characterization of `IsAnalyticBoundedX`. -/
@[simp, grind =]
theorem isAnalyticBoundedX_iff (f : ℝ → ℝ → ℝ) (fTilde : ℝ → ℂ → ℂ) (ρ M : ℝ) :
    IsAnalyticBoundedX f fTilde ρ M ↔
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, DifferentiableOn ℂ (fTilde y) (Complex.bernsteinEllipse ρ)) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, fTilde y (x : ℂ) = (f x y : ℂ)) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ z ∈ Complex.bernsteinEllipse ρ, ‖fTilde y z‖ ≤ M) ∧ 0 ≤ M :=
  Iff.rfl

/-- Supremum norm of a bivariate complex extension $\widetilde f$ over
$\mathcal E_{\rho_x} \times \mathcal E_{\rho_y}$. -/
noncomputable def analyticSupNormXY (fTilde : ℂ → ℂ → ℂ) (ρ_x ρ_y : ℝ) : ℝ :=
  sSup {r | ∃ z ∈ Complex.bernsteinEllipse ρ_x,
    ∃ w ∈ Complex.bernsteinEllipse ρ_y, r = ‖fTilde z w‖}

/-- Definitional formula for `analyticSupNormXY`. -/
theorem analyticSupNormXY_def (fTilde : ℂ → ℂ → ℂ) (ρ_x ρ_y : ℝ) :
    analyticSupNormXY fTilde ρ_x ρ_y = sSup {r | ∃ z ∈ Complex.bernsteinEllipse ρ_x,
      ∃ w ∈ Complex.bernsteinEllipse ρ_y, r = ‖fTilde z w‖} := rfl

/-- Joint Bernstein-ellipse analyticity and boundedness predicate for $f : \mathbb{R}^2 \to
\mathbb{R}$: $f$ extends to a jointly holomorphic function $\widetilde f$ on
$\mathcal E_{\rho_x} \times \mathcal E_{\rho_y}$ bounded in modulus by $M \ge 0$. -/
def IsAnalyticBoundedXY (f : ℝ → ℝ → ℝ) (fTilde : ℂ → ℂ → ℂ) (ρ_x ρ_y M : ℝ) : Prop :=
  DifferentiableOn ℂ (Function.uncurry fTilde)
      (Complex.bernsteinEllipse ρ_x ×ˢ Complex.bernsteinEllipse ρ_y) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, fTilde (x : ℂ) (y : ℂ) = (f x y : ℂ)) ∧
    (∀ z ∈ Complex.bernsteinEllipse ρ_x, ∀ w ∈ Complex.bernsteinEllipse ρ_y, ‖fTilde z w‖ ≤ M) ∧
    0 ≤ M

/-- Definitional formula for `IsAnalyticBoundedXY`. -/
theorem isAnalyticBoundedXY_def (f : ℝ → ℝ → ℝ) (fTilde : ℂ → ℂ → ℂ) (ρ_x ρ_y M : ℝ) :
    IsAnalyticBoundedXY f fTilde ρ_x ρ_y M = (DifferentiableOn ℂ (Function.uncurry fTilde)
        (Complex.bernsteinEllipse ρ_x ×ˢ Complex.bernsteinEllipse ρ_y) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, fTilde (x : ℂ) (y : ℂ) = (f x y : ℂ)) ∧
      (∀ z ∈ Complex.bernsteinEllipse ρ_x, ∀ w ∈ Complex.bernsteinEllipse ρ_y, ‖fTilde z w‖ ≤ M) ∧
      0 ≤ M) := rfl

/-- Characterization of `IsAnalyticBoundedXY`. -/
@[simp, grind =]
theorem isAnalyticBoundedXY_iff (f : ℝ → ℝ → ℝ) (fTilde : ℂ → ℂ → ℂ) (ρ_x ρ_y M : ℝ) :
    IsAnalyticBoundedXY f fTilde ρ_x ρ_y M ↔ (DifferentiableOn ℂ (Function.uncurry fTilde)
        (Complex.bernsteinEllipse ρ_x ×ˢ Complex.bernsteinEllipse ρ_y) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, fTilde (x : ℂ) (y : ℂ) = (f x y : ℂ)) ∧
      (∀ z ∈ Complex.bernsteinEllipse ρ_x, ∀ w ∈ Complex.bernsteinEllipse ρ_y, ‖fTilde z w‖ ≤ M) ∧
      0 ≤ M) := Iff.rfl

end Definitions

section WeightedChebyshev

/-- Uniform bound `|(T_n)(x)| ≤ 1` for Chebyshev polynomials of the first kind on `[-1, 1]`. -/
theorem abs_eval_T_real_le_one (n : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ n).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx.1 hx.2, Polynomial.Chebyshev.T_real_cos]; exact Real.abs_cos_le_one _

/-- Identity `z * star z = ‖z‖^2` on `ℂ`. -/
theorem complex_mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private noncomputable def openAnnulus (ρ : ℝ) : Set ℂ :=
  Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹

private lemma mem_openAnnulus_iff {ρ : ℝ} {z : ℂ} : z ∈ openAnnulus ρ ↔ ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ := by
  simp only [openAnnulus, Set.mem_sdiff, Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
    ENNReal.coe_lt_ofReal, Metric.mem_closedBall, dist_zero_right, not_le]; exact and_comm

private lemma inv_mem_openAnnulus {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ openAnnulus ρ) :
    z⁻¹ ∈ openAnnulus ρ := by
  rw [mem_openAnnulus_iff] at hz ⊢
  have hz0 : 0 < ‖z‖ := (inv_pos.mpr hρ).trans hz.1
  rw [norm_inv]; exact ⟨(inv_lt_inv₀ hρ hz0).mpr hz.2, (inv_lt_comm₀ hρ hz0).mp hz.1⟩

private lemma sphere_subset_openAnnulus {ρ r : ℝ} (hr1 : ρ⁻¹ < r) (hr2 : r < ρ) :
    Metric.sphere (0 : ℂ) r ⊆ openAnnulus ρ := fun _ hz ↦
  mem_openAnnulus_iff.mpr
    ⟨(mem_sphere_zero_iff_norm.mp hz).symm ▸ hr1, (mem_sphere_zero_iff_norm.mp hz).symm ▸ hr2⟩

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      obtain ⟨hsi, hsum⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hii := hf i (Finset.mem_insert_self i s); simp only [Finset.sum_insert hi]
      exact ⟨hii.add hsi, (intervalIntegral.integral_add hii hsi).trans (by rw [hsum])⟩

private lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]
    have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [intervalIntegral.integral_congr (fun θ _ ↦ show
        Complex.exp ((k : ℂ) * θ * Complex.I) = Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ))
        by ring_nf), integral_exp_mul_complex hc]
    have h2pi : ((k : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    have h0 : ((k : ℂ) * Complex.I) * ((0 : ℝ) : ℂ) = 0 := by simp
    rw [h2pi, h0, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, Complex.exp_zero,
      sub_self, zero_div]

private lemma bessel_circle_finset (f : ℝ → ℂ) (hf : Continuous f) (s : Finset ℤ) :
    ∑ m ∈ s, ‖(2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, f θ * Complex.exp (-(m : ℂ) * θ * Complex.I)‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2 := by
  let c : ℤ → ℂ := fun m ↦ (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..2 * Real.pi, f θ * Complex.exp (-(m : ℂ) * θ * Complex.I)
  let S : ℝ → ℂ := fun θ ↦ ∑ m ∈ s, c m * Complex.exp ((m : ℂ) * θ * Complex.I)
  have hexp : ∀ k : ℤ, Continuous fun θ : ℝ ↦ Complex.exp ((k : ℂ) * θ * Complex.I) := fun k ↦
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.const_mul (k : ℂ)).mul_const Complex.I)
  have hS_cont : Continuous S := continuous_finset_sum' s fun m _ ↦ continuous_const.mul (hexp m)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hint_c : ∀ m : ℤ,
      ∫ θ in (0 : ℝ)..2 * Real.pi, f θ * Complex.exp (-(m : ℂ) * θ * Complex.I) =
        (2 * Real.pi : ℂ) * c m := fun m ↦ by
    dsimp [c]; rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h2pi_pos.ne'), one_mul]
  have hstar_exp : ∀ (m : ℤ) (θ : ℝ),
      star (Complex.exp ((m : ℂ) * θ * Complex.I)) = Complex.exp (-(m : ℂ) * θ * Complex.I) :=
    fun m θ ↦ by rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have hre_comm : ∀ g : ℝ → ℂ, Continuous g →
      ∫ θ in (0 : ℝ)..2 * Real.pi, (g θ).re = (∫ θ in (0 : ℝ)..2 * Real.pi, g θ).re :=
    fun g hg ↦ Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable 0 (2 * Real.pi))
  have hcross : ∫ θ in (0 : ℝ)..2 * Real.pi, 2 * (f θ * star (S θ)).re =
      2 * (2 * Real.pi * ∑ m ∈ s, ‖c m‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul,
      hre_comm (fun θ ↦ f θ * star (S θ)) (hf.mul (continuous_star.comp hS_cont))]
    have hcongr : (∫ θ in (0 : ℝ)..2 * Real.pi, f θ * star (S θ)) = ∫ θ in (0 : ℝ)..2 * Real.pi,
        ∑ m ∈ s, star (c m) * (f θ * Complex.exp (-(m : ℂ) * θ * Complex.I)) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp only [S]; rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [star_mul', hstar_exp m θ]; ring
    have hexp_neg : ∀ m : ℤ, Continuous fun θ : ℝ ↦ Complex.exp (-(m : ℂ) * θ * Complex.I) :=
      fun m ↦ by simpa only [Int.cast_neg, neg_mul] using hexp (-m)
    rw [hcongr, (intervalIntegral_finset_sum' s (a := 0) (b := 2 * Real.pi)
      (f := fun m θ ↦ star (c m) * (f θ * Complex.exp (-(m : ℂ) * θ * Complex.I)))
      fun m _ ↦ (continuous_const.mul (hf.mul (hexp_neg m))).intervalIntegrable
        0 (2 * Real.pi)).2]
    have hsum_eq : (∑ m ∈ s, ∫ θ in (0 : ℝ)..2 * Real.pi,
          star (c m) * (f θ * Complex.exp (-(m : ℂ) * θ * Complex.I))) =
        ∑ m ∈ s, (2 * Real.pi : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun m _ ↦ by
        have h1 : star (c m) * ((2 * Real.pi : ℂ) * c m) =
            (2 * Real.pi : ℂ) * (c m * star (c m)) := by ring
        rw [intervalIntegral.integral_const_mul, hint_c m, h1, complex_mul_star_eq_norm_sq]
    simp only [hsum_eq, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, mul_zero, sub_zero, Finset.mul_sum]
  have hdiag : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖S θ‖ ^ 2 = 2 * Real.pi * ∑ m ∈ s, ‖c m‖ ^ 2 := by
    simp_rw [fun θ ↦ (by rw [complex_mul_star_eq_norm_sq, Complex.ofReal_re] :
      ‖S θ‖ ^ 2 = (S θ * star (S θ)).re)]
    rw [hre_comm (fun θ ↦ S θ * star (S θ)) (hS_cont.mul (continuous_star.comp hS_cont))]
    have hcongr : (∫ θ in (0 : ℝ)..2 * Real.pi, S θ * star (S θ)) = ∫ θ in (0 : ℝ)..2 * Real.pi,
        ∑ m ∈ s, ∑ k ∈ s, (c m * star (c k)) * Complex.exp (((m - k : ℤ) : ℂ) * θ * Complex.I) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp only [S]; rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [star_mul', hstar_exp k θ]
        have hexp_mk :
            Complex.exp ((m : ℂ) * θ * Complex.I) * Complex.exp (-(k : ℂ) * θ * Complex.I) =
              Complex.exp (((m - k : ℤ) : ℂ) * θ * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination (c m * star (c k)) * hexp_mk
    rw [hcongr, (intervalIntegral_finset_sum' s (a := 0) (b := 2 * Real.pi)
      (f := fun m θ ↦ ∑ k ∈ s, (c m * star (c k)) * Complex.exp (((m - k : ℤ) : ℂ) * θ * Complex.I))
      fun m _ ↦ (continuous_finset_sum' s fun k _ ↦
        continuous_const.mul (hexp (m - k))).intervalIntegrable 0 (2 * Real.pi)).2]
    have hsum_eq : (∑ m ∈ s, ∫ θ in (0 : ℝ)..2 * Real.pi,
          ∑ k ∈ s, (c m * star (c k)) * Complex.exp (((m - k : ℤ) : ℂ) * θ * Complex.I)) =
        ∑ m ∈ s, (2 * Real.pi : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [(intervalIntegral_finset_sum' s (a := 0) (b := 2 * Real.pi)
        (f := fun k θ ↦ (c m * star (c k)) * Complex.exp (((m - k : ℤ) : ℂ) * θ * Complex.I))
        fun k _ ↦ (continuous_const.mul (hexp (m - k))).intervalIntegrable 0 (2 * Real.pi)).2,
        Finset.sum_eq_single m]
      · have h1 : (c m * star (c m)) * (2 * Real.pi : ℂ) =
            (2 * Real.pi : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) := by rw [complex_mul_star_eq_norm_sq]; ring
        rw [intervalIntegral.integral_const_mul, sub_self, integral_exp_int_mul_I 0,
          ite_eq_left rfl, h1]
      · intro k _ hkm
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I (m - k),
          ite_eq_right (sub_ne_zero.mpr hkm.symm), mul_zero]
      · exact fun hm' ↦ absurd hm hm'
    simp only [hsum_eq, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, mul_zero, sub_zero, Finset.mul_sum]
  have hi1 : IntervalIntegrable (fun θ ↦ ‖f θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable (fun θ ↦ 2 * (f θ * star (S θ)).re) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_const.mul
    (Complex.continuous_re.comp (hf.mul (continuous_star.comp hS_cont)))).intervalIntegrable
    0 (2 * Real.pi)
  have hi3 : IntervalIntegrable (fun θ ↦ ‖S θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hS_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hexp_int : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ - S θ‖ ^ 2 =
      (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2) -
        (∫ θ in (0 : ℝ)..2 * Real.pi, 2 * (f θ * star (S θ)).re) +
        (∫ θ in (0 : ℝ)..2 * Real.pi, ‖S θ‖ ^ 2) := by
    have hpt : ∀ θ : ℝ, ‖f θ - S θ‖ ^ 2 = ‖f θ‖ ^ 2 - 2 * (f θ * star (S θ)).re + ‖S θ‖ ^ 2 :=
      fun θ ↦ by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ - S θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ ↦ sq_nonneg _
  have hle : 2 * Real.pi * ∑ m ∈ s, ‖c m‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2 := by
    linarith
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h2pi_pos.le)).trans_eq'
    (by rw [← mul_assoc, inv_mul_cancel₀ h2pi_pos.ne', one_mul])

private lemma bessel_circle_le_sq (f : ℝ → ℂ) (hf : Continuous f) (M : ℝ)
    (hf_bdd : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖f θ‖ ≤ M) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2 ≤ M ^ 2 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hint : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2 ≤ (2 * Real.pi) * M ^ 2 :=
    (intervalIntegral.integral_mono_on h2pi_pos.le
      ((hf.norm.pow 2).intervalIntegrable 0 (2 * Real.pi))
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := M ^ 2))
      fun θ hθ ↦ pow_le_pow_left₀ (norm_nonneg _) (hf_bdd θ hθ) 2).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2pi_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ h2pi_pos.ne', one_mul])

private lemma bessel_torus_finset (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F))
    (M : ℝ) (hF_bdd : ∀ θ φ : ℝ, ‖F θ φ‖ ≤ M) (s t : Finset ℤ) :
    ∑ j ∈ s, ∑ k ∈ t,
        ‖(2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            ((2 * Real.pi : ℂ)⁻¹ *
              ∫ φ in (0 : ℝ)..2 * Real.pi, F θ φ * Complex.exp (-(k : ℂ) * φ * Complex.I)) *
              Complex.exp (-(j : ℂ) * θ * Complex.I)‖ ^ 2 ≤ M ^ 2 := by
  let g : ℤ → ℝ → ℂ := fun k θ ↦ (2 * Real.pi : ℂ)⁻¹ *
    ∫ φ in (0 : ℝ)..2 * Real.pi, F θ φ * Complex.exp (-(k : ℂ) * φ * Complex.I)
  have hg_cont : ∀ k : ℤ, Continuous (g k) := fun k ↦
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hF.comp (continuous_fst.prodMk continuous_snd)).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).const_mul (-(k : ℂ)) |>.mul_const
          Complex.I))) 0 (2 * Real.pi))
  have hg_bessel : ∀ θ : ℝ, ∑ k ∈ t, ‖g k θ‖ ^ 2 ≤ M ^ 2 := fun θ ↦
    (bessel_circle_finset (fun φ ↦ F θ φ) (hF.comp (continuous_const.prodMk continuous_id)) t).trans
      (bessel_circle_le_sq (fun φ ↦ F θ φ) (hF.comp (continuous_const.prodMk continuous_id)) M
        fun φ _ ↦ hF_bdd θ φ)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨hsum_int_able, hsum_int⟩ := intervalIntegral_finset_sum' t (a := 0) (b := 2 * Real.pi)
    (f := fun k θ ↦ ‖g k θ‖ ^ 2)
    fun k _ ↦ ((hg_cont k).norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
  rw [Finset.sum_comm]
  calc ∑ k ∈ t, ∑ j ∈ s, ‖(2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, g k θ * Complex.exp (-(j : ℂ) * θ * Complex.I)‖ ^ 2
      ≤ ∑ k ∈ t, (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g k θ‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ bessel_circle_finset (g k) (hg_cont k) s
    _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ k ∈ t, ‖g k θ‖ ^ 2 := by
          rw [← Finset.mul_sum, hsum_int]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, M ^ 2 :=
          mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on h2pi_pos.le hsum_int_able
            (intervalIntegrable_const (μ := MeasureTheory.volume) (c := M ^ 2))
            fun θ _ ↦ hg_bessel θ) (inv_nonneg.mpr h2pi_pos.le)
    _ = M ^ 2 := by simp; field_simp

private lemma circleLaurentCoeff_mul_zpow_eq {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (m : ℤ) :
    TauCeti.circleLaurentCoeff G 0 r m * (r : ℂ) ^ m = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        G (circleMap 0 r θ) * Complex.exp (-(m : ℂ) * θ * Complex.I) := by
  rw [TauCeti.circleLaurentCoeff_def]; dsimp only [circleIntegral]; simp_rw [smul_eq_mul]
  have hpull : ((2 * Real.pi : ℂ) * Complex.I)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
          deriv (circleMap 0 r) θ * ((circleMap 0 r θ - 0) ^ (-m - 1) * G (circleMap 0 r θ))) *
        (r : ℂ) ^ m = (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.I⁻¹ * (deriv (circleMap 0 r) θ *
          ((circleMap 0 r θ - 0) ^ (-m - 1) * G (circleMap 0 r θ)) * (r : ℂ) ^ m) := by
    rw [mul_assoc, ← intervalIntegral.integral_mul_const ((r : ℂ) ^ m), mul_inv, mul_assoc,
      ← intervalIntegral.integral_const_mul Complex.I⁻¹]
  rw [hpull]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [deriv_circleMap, circleMap_zero, sub_zero, mul_zpow]
  have hr_pow : (r : ℂ) * (r : ℂ) ^ (-m - 1) * (r : ℂ) ^ m = 1 := by
    rw [mul_assoc, ← zpow_add₀ hrC, show (-m - 1 : ℤ) + m = -1 by ring, zpow_neg_one,
      mul_inv_cancel₀ hrC]
  have hexp_pow :
      Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-m - 1) =
        Complex.exp (-(m : ℂ) * θ * Complex.I) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hreass : Complex.I⁻¹ * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
            ((r : ℂ) ^ (-m - 1) * (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-m - 1) *
              G ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * (r : ℂ) ^ m) =
        (Complex.I⁻¹ * Complex.I) * ((r : ℂ) * (r : ℂ) ^ (-m - 1) * (r : ℂ) ^ m) *
          (Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-m - 1)) *
          G ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
  rw [hreass, inv_mul_cancel₀ Complex.I_ne_zero, one_mul, hr_pow, one_mul, hexp_pow, mul_comm]

private lemma norm_circleLaurentCoeff_mul_sq {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ‖TauCeti.circleLaurentCoeff G 0 r m‖ ^ 2 * r ^ (2 * m) =
      ‖(2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          G (circleMap 0 r θ) * Complex.exp (-((m : ℤ) : ℂ) * θ * Complex.I)‖ ^ 2 := by
  rw [← circleLaurentCoeff_mul_zpow_eq hr (m : ℤ), norm_mul, mul_pow, norm_zpow,
    Complex.norm_real, Real.norm_of_nonneg hr.le, zpow_natCast, ← pow_mul, mul_comm m 2]

private lemma laurent_annulus_joukowsky {ρ : ℝ} (hρ : 1 < ρ) {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (openAnnulus ρ)) (hH_inv : ∀ w ∈ openAnnulus ρ, H w⁻¹ = H w) :
    TauCeti.HasLaurentSeriesOnAnnulus H (TauCeti.circleLaurentCoeff H 0 1) 0 ρ⁻¹
        (ENNReal.ofReal ρ) ∧
      (∀ m : ℤ, TauCeti.circleLaurentCoeff H 0 1 (-m) = TauCeti.circleLaurentCoeff H 0 1 m) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦
          TauCeti.circleLaurentCoeff H 0 1 m * ((chebyshevWeight m : ℝ) : ℂ) *
            (Polynomial.Chebyshev.T ℂ m).eval (Complex.joukowsky z)) (H z) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hone_lt : ENNReal.ofReal 1 < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ
  have hser := hH_diff.hasLaurentSeriesOnAnnulus (inv_nonneg.mpr hρ0.le) hinv_lt hone_lt
  let a : ℤ → ℂ := TauCeti.circleLaurentCoeff H 0 1
  have hser_neg : TauCeti.HasLaurentSeriesOnAnnulus H (fun m ↦ a (-m)) 0 ρ⁻¹
      (ENNReal.ofReal ρ) := by
    rw [TauCeti.hasLaurentSeriesOnAnnulus_iff]
    refine ⟨inv_nonneg.mpr hρ0.le, hser.r_lt, fun w hw ↦ ?_⟩
    have hsum_inv := hser.hasSum (inv_mem_openAnnulus hρ0 hw)
    rw [← hH_inv w hw, ← (Equiv.neg ℤ).hasSum_iff]; refine hsum_inv.congr_fun fun m ↦ ?_
    simp only [Function.comp_def, Equiv.neg_apply, neg_neg, sub_zero, smul_eq_mul]
    rw [inv_zpow, zpow_neg]
  have ha_even : ∀ m : ℤ, a (-m) = a m := fun m ↦ congr_fun (hser_neg.coeff_unique hser) m
  refine ⟨hser, ha_even, fun z hz_sph ↦ ?_⟩
  have hz_ann : z ∈ openAnnulus ρ := sphere_subset_openAnnulus hinv_lt hρ hz_sph
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz_sph).symm ▸ one_ne_zero)
  have hneg' : HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℂ) else z ^ (-(m : ℤ)) * a m)
      (TauCeti.laurentNegPart a 0 z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_one_ne_zero]
    refine (hser.hasSum_laurentNegPart hz_ann.2).congr_fun fun m ↦ ?_
    rw [sub_zero, smul_eq_mul, Nat.cast_succ]
    exact congrArg (fun x ↦ z ^ (-((m : ℤ) + 1)) * x) (ha_even ((m : ℤ) + 1)).symm
  have hcomb : HasSum (fun m : ℕ ↦
      (z - 0) ^ (m : ℤ) • a m + if m = 0 then (0 : ℂ) else z ^ (-(m : ℤ)) * a m) (H z) :=
    (hser.eq_laurentPosPart_add_laurentNegPart hz_ann) ▸
      (hser.hasSum_laurentPosPart hz_ann.1).add hneg'
  refine hcomb.congr_fun fun m ↦ ?_
  simp only [sub_zero, smul_eq_mul]
  rcases eq_or_ne m 0 with rfl | hm0
  · dsimp only [a]; simp
  · rw [ite_eq_right hm0]
    have hTm := Complex.eval_chebyshevT_joukowsky hz0 (m : ℤ)
    rcases Nat.exists_eq_succ_of_ne_zero hm0 with ⟨k, rfl⟩
    rw [chebyshevWeight_succ, hTm]
    dsimp only [a]
    push_cast
    rw [show -((k : ℤ) + 1) = -1 - (k : ℤ) by ring]
    ring

/-- **Proposition B.1, Part 1** (`prop:weighted-chebyshev`): weighted $\ell^2$ Chebyshev bound and
absolutely and uniformly convergent expansion on $[-1, 1]$ for a function admitting a bounded
holomorphic extension to `Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem weighted_chebyshev_univariate {ρ M : ℝ} (hρ : 1 < ρ)
    (g : ℝ → ℂ) (gTilde : ℂ → ℂ) (hgDiff : DifferentiableOn ℂ gTilde (Complex.bernsteinEllipse ρ))
    (hgExt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, gTilde (x : ℂ) = g x)
    (hgBdd : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖gTilde z‖ ≤ M) :
    ∃ b : ℕ → ℂ,
      Summable (fun m ↦ ‖b m‖ ^ 2) ∧
      (∑' m : ℕ, ‖b m‖ ^ 2 ≤ M ^ 2) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        HasSum (fun m : ℕ ↦
          b m * ((chebyshevWeight m : ℝ) : ℂ) * ((ρ : ℂ) ^ (-(m : ℤ))) *
            (((Polynomial.Chebyshev.T ℝ m).eval x : ℝ) : ℂ)) (g x)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        Summable (fun m : ℕ ↦
          ‖b m * ((chebyshevWeight m : ℝ) : ℂ) * ((ρ : ℂ) ^ (-(m : ℤ))) *
            (((Polynomial.Chebyshev.T ℝ m).eval x : ℝ) : ℂ)‖)) ∧
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun x : ℝ ↦
          ∑ m ∈ Finset.range N,
            b m * ((chebyshevWeight m : ℝ) : ℂ) * ((ρ : ℂ) ^ (-(m : ℤ))) *
              (((Polynomial.Chebyshev.T ℝ m).eval x : ℝ) : ℂ))
        g Filter.atTop (Set.Icc (-1 : ℝ) 1) := by
  have h0_mem : (0 : ℂ) ∈ Complex.bernsteinEllipse ρ :=
    Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hM : 0 ≤ M := (norm_nonneg (gTilde 0)).trans (hgBdd 0 h0_mem)
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  let G : ℂ → ℂ := gTilde ∘ Complex.joukowsky
  have hmaps : Set.MapsTo Complex.joukowsky (openAnnulus ρ) (Complex.bernsteinEllipse ρ) :=
    fun _ hz ↦ Complex.joukowsky_mem_bernsteinEllipse
      (mem_openAnnulus_iff.mp hz).1 (mem_openAnnulus_iff.mp hz).2
  have h0_notMem : (0 : ℂ) ∉ openAnnulus ρ := fun h0 ↦ by
    have hlt := (mem_openAnnulus_iff.mp h0).1; simp only [norm_zero] at hlt
    linarith [inv_pos.mpr hρ0]
  have hG_diff : DifferentiableOn ℂ G (openAnnulus ρ) :=
    hgDiff.comp (Complex.differentiableOn_joukowsky h0_notMem) hmaps
  obtain ⟨hser, _, hcheb⟩ :=
    laurent_annulus_joukowsky hρ hG_diff (fun w _ ↦ by simp [G, Complex.joukowsky_inv])
  let a : ℤ → ℂ := TauCeti.circleLaurentCoeff G 0 1
  have hfin_r : ∀ r ∈ Set.Ioo (1 : ℝ) ρ, ∀ N : ℕ,
      ∑ m ∈ Finset.range (N + 1), ‖a m‖ ^ 2 * r ^ (2 * m) ≤ M ^ 2 := fun r ⟨hr1, hrρ⟩ N ↦ by
    have hr0 : 0 < r := zero_lt_one.trans hr1; have hinv_r : ρ⁻¹ < r := hinv_lt.trans hr1
    have hr_lt : ENNReal.ofReal r < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hrρ
    let f_r : ℝ → ℂ := fun θ ↦ G (circleMap 0 r θ)
    have hf_cont : Continuous f_r :=
      hG_diff.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦
        sphere_subset_openAnnulus hinv_r hrρ (circleMap_mem_sphere 0 hr0.le θ)
    have hbessel :=
      (bessel_circle_finset f_r hf_cont (Finset.image Int.ofNat (Finset.range (N + 1)))).trans
        (bessel_circle_le_sq f_r hf_cont M fun θ _ ↦
          hgBdd _ (hmaps (sphere_subset_openAnnulus hinv_r hrρ (circleMap_mem_sphere 0 hr0.le θ))))
    rw [Finset.sum_image (fun m _ n _ hmn ↦ Int.ofNat.inj hmn)] at hbessel
    refine (Finset.sum_le_sum fun m _ ↦ le_of_eq ?_).trans hbessel
    dsimp only [a]; rw [← hser.circleLaurentCoeff_eq hinv_r hr_lt (m : ℤ)]
    exact norm_circleLaurentCoeff_mul_sq hr0 m
  have hfin_ρ : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), ‖a m‖ ^ 2 * ρ ^ (2 * m) ≤ M ^ 2 := fun N ↦
    le_of_tendsto ((continuous_finset_sum' (Finset.range (N + 1)) fun m _ ↦
        continuous_const.mul (continuous_pow (2 * m))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) (Filter.eventually_of_mem (Ioo_mem_nhdsLT hρ) fun r hr ↦ hfin_r r hr N)
  let b : ℕ → ℂ := fun m ↦ (ρ : ℂ) ^ m * a m
  have hb_norm_sq : ∀ m : ℕ, ‖b m‖ ^ 2 = ‖a m‖ ^ 2 * ρ ^ (2 * m) := fun m ↦ by
    simp only [b, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, mul_pow,
      ← pow_mul, mul_comm m 2]; ring
  have hsum_range : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖b m‖ ^ 2 ≤ M ^ 2 := fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [sq_nonneg M]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      simpa only [hb_norm_sq] using hfin_ρ k
  have hb_summable : Summable (fun m ↦ ‖b m‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_range
  let term : ℕ → ℝ → ℂ := fun m x ↦
    b m * ((chebyshevWeight m : ℝ) : ℂ) * ((ρ : ℂ) ^ (-(m : ℤ))) *
      (((Polynomial.Chebyshev.T ℝ m).eval x : ℝ) : ℂ)
  have hhasSum : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasSum (fun m : ℕ ↦ term m x) (g x) := fun x hx ↦ by
    have hx_mem : (x : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := ⟨x, hx, rfl⟩
    rw [← Complex.image_joukowsky_sphere_one] at hx_mem
    obtain ⟨z, hz_sph, hzx⟩ := hx_mem
    have hsum_z := hcheb z hz_sph
    rw [(by simp only [G, Function.comp_apply, hzx, hgExt x hx] : G z = g x)] at hsum_z
    refine hsum_z.congr_fun fun m ↦ ?_
    dsimp only [term, b, a]; rw [Polynomial.Chebyshev.complex_ofReal_eval_T, ← hzx]
    have hpow : (ρ : ℂ) ^ m * (ρ : ℂ) ^ (-(m : ℤ)) = 1 := by
      rw [← zpow_natCast (ρ : ℂ) m, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hρ0.ne'),
        add_neg_cancel, zpow_zero]
    linear_combination (TauCeti.circleLaurentCoeff G 0 1 m * ((chebyshevWeight m : ℝ) : ℂ) *
      (Polynomial.Chebyshev.T ℂ m).eval (Complex.joukowsky z)) * hpow
  let u : ℕ → ℝ := fun m ↦ ‖b m‖ ^ 2 + (ρ⁻¹ ^ 2) ^ m
  have hu_sum : Summable u :=
    hb_summable.add (summable_geometric_of_lt_one (sq_nonneg ρ⁻¹)
      (pow_lt_one₀ (inv_nonneg.mpr hρ0.le) hinv_lt two_ne_zero))
  have hterm_le : ∀ m : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖term m x‖ ≤ u m := by
    intro m x hx
    have hwnn := chebyshevWeight_nonneg m
    have hnorm : ‖term m x‖ ≤ 2 * ‖b m‖ * ρ⁻¹ ^ m := by
      simp only [term, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        zpow_neg, zpow_natCast, abs_of_nonneg hwnn, abs_of_nonneg hρ0.le]
      calc ‖b m‖ * chebyshevWeight m * (ρ ^ m)⁻¹ * |(Polynomial.Chebyshev.T ℝ m).eval x|
          ≤ ‖b m‖ * 2 * (ρ ^ m)⁻¹ * 1 := by
            have hw := chebyshevWeight_le_two m
            have hT := abs_eval_T_real_le_one m hx
            gcongr
        _ = 2 * ‖b m‖ * ρ⁻¹ ^ m := by rw [inv_pow]; ring
    have hamgm : 2 * ‖b m‖ * ρ⁻¹ ^ m ≤ ‖b m‖ ^ 2 + (ρ⁻¹ ^ 2) ^ m := by
      have hsq : (‖b m‖ - ρ⁻¹ ^ m) ^ 2 ≥ 0 := sq_nonneg _
      have hpow_eq : (ρ⁻¹ ^ m) ^ 2 = (ρ⁻¹ ^ 2) ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul]
      linarith
    exact hnorm.trans hamgm
  have habs_sum : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Summable (fun m : ℕ ↦ ‖term m x‖) :=
    fun x hx ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ hterm_le m x hx) hu_sum
  have hunif : TendstoUniformlyOn
      (fun N : ℕ ↦ fun x : ℝ ↦ ∑ m ∈ Finset.range N, term m x)
      g Filter.atTop (Set.Icc (-1 : ℝ) 1) :=
    (tendstoUniformlyOn_tsum_nat hu_sum hterm_le).congr_right
      fun x hx ↦ (hhasSum x hx).tsum_eq
  exact ⟨b, hb_summable, hb_summable.tsum_le_of_sum_range_le hsum_range,
    hhasSum, habs_sum, hunif⟩

/-- **Proposition B.1, Part 2** (`prop:weighted-chebyshev`): bivariate weighted $\ell^2$ Chebyshev
bound and absolutely and uniformly convergent expansion on $[-1, 1]^2$ for a function admitting a
bounded holomorphic extension to `Complex.bernsteinEllipse ρ_x ×ˢ Complex.bernsteinEllipse ρ_y`
($\rho_x, \rho_y > 1$). -/
theorem weighted_chebyshev_bivariate {ρ_x ρ_y M : ℝ} (hρx : 1 < ρ_x) (hρy : 1 < ρ_y)
    (g : ℝ → ℝ → ℂ) (gTilde : ℂ → ℂ → ℂ)
    (hgDiff : DifferentiableOn ℂ (Function.uncurry gTilde)
      (Complex.bernsteinEllipse ρ_x ×ˢ Complex.bernsteinEllipse ρ_y))
    (hgExt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      gTilde (x : ℂ) (y : ℂ) = g x y)
    (hgBdd : ∀ z ∈ Complex.bernsteinEllipse ρ_x, ∀ w ∈ Complex.bernsteinEllipse ρ_y,
      ‖gTilde z w‖ ≤ M) :
    ∃ c : ℕ → ℕ → ℂ,
      Summable (fun pq : ℕ × ℕ ↦ ‖c pq.1 pq.2‖ ^ 2) ∧
      (∑' p : ℕ, ∑' q : ℕ, ‖c p q‖ ^ 2 ≤ M ^ 2) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        HasSum (fun pq : ℕ × ℕ ↦
          c pq.1 pq.2 * ((chebyshevWeight pq.1 : ℝ) : ℂ) * ((chebyshevWeight pq.2 : ℝ) : ℂ) *
            ((ρ_x : ℂ) ^ (-(pq.1 : ℤ))) * ((ρ_y : ℂ) ^ (-(pq.2 : ℤ))) *
            (((Polynomial.Chebyshev.T ℝ pq.1).eval x : ℝ) : ℂ) *
            (((Polynomial.Chebyshev.T ℝ pq.2).eval y : ℝ) : ℂ)) (g x y)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        Summable (fun pq : ℕ × ℕ ↦
          ‖c pq.1 pq.2 * ((chebyshevWeight pq.1 : ℝ) : ℂ) * ((chebyshevWeight pq.2 : ℝ) : ℂ) *
            ((ρ_x : ℂ) ^ (-(pq.1 : ℤ))) * ((ρ_y : ℂ) ^ (-(pq.2 : ℤ))) *
            (((Polynomial.Chebyshev.T ℝ pq.1).eval x : ℝ) : ℂ) *
            (((Polynomial.Chebyshev.T ℝ pq.2).eval y : ℝ) : ℂ)‖)) ∧
      TendstoUniformlyOn
        (fun s : Finset (ℕ × ℕ) ↦ fun p : ℝ × ℝ ↦
          ∑ pq ∈ s,
            c pq.1 pq.2 * ((chebyshevWeight pq.1 : ℝ) : ℂ) * ((chebyshevWeight pq.2 : ℝ) : ℂ) *
              ((ρ_x : ℂ) ^ (-(pq.1 : ℤ))) * ((ρ_y : ℂ) ^ (-(pq.2 : ℤ))) *
              (((Polynomial.Chebyshev.T ℝ pq.1).eval p.1 : ℝ) : ℂ) *
              (((Polynomial.Chebyshev.T ℝ pq.2).eval p.2 : ℝ) : ℂ))
        (Function.uncurry g) Filter.atTop (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  have h0_mem_x : (0 : ℂ) ∈ Complex.bernsteinEllipse ρ_x :=
    Complex.ofReal_Icc_subset_bernsteinEllipse hρx ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have h0_mem_y : (0 : ℂ) ∈ Complex.bernsteinEllipse ρ_y :=
    Complex.ofReal_Icc_subset_bernsteinEllipse hρy ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hM : 0 ≤ M := (norm_nonneg (gTilde 0 0)).trans (hgBdd 0 h0_mem_x 0 h0_mem_y)
  have hρx0 : 0 < ρ_x := zero_lt_one.trans hρx
  have hρy0 : 0 < ρ_y := zero_lt_one.trans hρy
  have hinv_x : ρ_x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρx
  have hinv_y : ρ_y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρy
  let F : ℂ → ℂ → ℂ := fun ζ ω ↦ gTilde (Complex.joukowsky ζ) (Complex.joukowsky ω)
  have hmaps_x : Set.MapsTo Complex.joukowsky (openAnnulus ρ_x) (Complex.bernsteinEllipse ρ_x) :=
    fun _ hz ↦ Complex.joukowsky_mem_bernsteinEllipse
      (mem_openAnnulus_iff.mp hz).1 (mem_openAnnulus_iff.mp hz).2
  have hmaps_y : Set.MapsTo Complex.joukowsky (openAnnulus ρ_y) (Complex.bernsteinEllipse ρ_y) :=
    fun _ hw ↦ Complex.joukowsky_mem_bernsteinEllipse
      (mem_openAnnulus_iff.mp hw).1 (mem_openAnnulus_iff.mp hw).2
  have h0_x : (0 : ℂ) ∉ openAnnulus ρ_x := fun h0 ↦ by
    have hlt := (mem_openAnnulus_iff.mp h0).1; simp only [norm_zero] at hlt; linarith
      [inv_pos.mpr hρx0]
  have h0_y : (0 : ℂ) ∉ openAnnulus ρ_y := fun h0 ↦ by
    have hlt := (mem_openAnnulus_iff.mp h0).1; simp only [norm_zero] at hlt; linarith
      [inv_pos.mpr hρy0]
  have hF_diff : DifferentiableOn ℂ (Function.uncurry F) (openAnnulus ρ_x ×ˢ openAnnulus ρ_y) :=
    hgDiff.comp (((Complex.differentiableOn_joukowsky h0_x).comp differentiableOn_fst
        fun p hp ↦ (Set.mem_prod.mp hp).1).prodMk
      ((Complex.differentiableOn_joukowsky h0_y).comp differentiableOn_snd
        fun p hp ↦ (Set.mem_prod.mp hp).2))
      fun p hp ↦ ⟨hmaps_x (Set.mem_prod.mp hp).1, hmaps_y (Set.mem_prod.mp hp).2⟩
  have hslice_y : ∀ ζ ∈ openAnnulus ρ_x, DifferentiableOn ℂ (F ζ) (openAnnulus ρ_y) :=
    fun ζ hζ ↦ hF_diff.comp
      (DifferentiableOn.prodMk (differentiableOn_const (c := ζ)) differentiableOn_id)
      fun ω hω ↦ ⟨hζ, hω⟩
  let h_coeff : ℤ → ℂ → ℂ := fun k ζ ↦ TauCeti.circleLaurentCoeff (F ζ) 0 1 k
  have hh_diff : ∀ k : ℤ, DifferentiableOn ℂ (h_coeff k) (openAnnulus ρ_x) := by
    intro k; let Φ : ℂ × ℂ → ℂ := fun p ↦ p.2 ^ (-k - 1) * F p.1 p.2
    have hΦ_diff : DifferentiableOn ℂ Φ (openAnnulus ρ_x ×ˢ openAnnulus ρ_y) :=
      (hF_diff.mul ((differentiableOn_zpow (-k - 1) (openAnnulus ρ_y)
        (Or.inl h0_y)).comp differentiableOn_snd fun p hp ↦ (Set.mem_prod.mp hp).2)).congr
        fun p _ ↦ mul_comm _ _
    have hΦ_ana : AnalyticOnNhd ℂ Φ (openAnnulus ρ_x ×ˢ Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
      refine (hΦ_diff.analyticOnNhd_of_finiteDimensional
        ((Metric.isOpen_eball.sdiff Metric.isClosed_closedBall).prod
          (Metric.isOpen_eball.sdiff Metric.isClosed_closedBall))).mono
        (Set.prod_mono Set.Subset.rfl ?_)
      rw [abs_one]; exact sphere_subset_openAnnulus hinv_y hρy
    have hceq : h_coeff k =
        fun ζ ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ω in C(0, (1 : ℝ)), Φ (ζ, ω) := by
      ext ζ; simp only [h_coeff, TauCeti.circleLaurentCoeff_def, Φ, sub_zero, smul_eq_mul]
    rw [hceq]
    exact (analyticOnNhd_const.smul (TauCeti.analyticOnNhd_circleIntegral hΦ_ana)).differentiableOn
  have hh_inv : ∀ k : ℤ, ∀ ζ ∈ openAnnulus ρ_x, h_coeff k ζ⁻¹ = h_coeff k ζ := fun k ζ _ ↦ by
    simp only [h_coeff, F, Complex.joukowsky_inv]
  let a : ℤ → ℤ → ℂ := fun j k ↦ TauCeti.circleLaurentCoeff (h_coeff k) 0 1 j
  have ha_eq_r : ∀ r_x ∈ Set.Ioo (1 : ℝ) ρ_x, ∀ r_y ∈ Set.Ioo (1 : ℝ) ρ_y, ∀ j k : ℤ,
      TauCeti.circleLaurentCoeff (fun ζ ↦ TauCeti.circleLaurentCoeff (F ζ) 0 r_y k) 0 r_x j =
        a j k := by
    intro r_x ⟨hrx1, hrxρ⟩ r_y ⟨hry1, hryρ⟩ j k
    have hinner_eq : Set.EqOn (fun ζ ↦ TauCeti.circleLaurentCoeff (F ζ) 0 r_y k) (h_coeff k)
        (Metric.sphere (0 : ℂ) r_x) := fun ζ hζ ↦
      ((hslice_y ζ
        (sphere_subset_openAnnulus (hinv_x.trans hrx1) hrxρ hζ)).hasLaurentSeriesOnAnnulus
        (inv_nonneg.mpr hρy0.le) hinv_y
        ((ENNReal.ofReal_lt_ofReal_iff hρy0).mpr (hry1.trans hryρ))).circleLaurentCoeff_eq
        (hinv_y.trans hry1) ((ENNReal.ofReal_lt_ofReal_iff hρy0).mpr hryρ) k
    rw [TauCeti.circleLaurentCoeff_congr (zero_lt_one.trans hrx1).le hinner_eq j]
    exact ((hh_diff k).hasLaurentSeriesOnAnnulus (inv_nonneg.mpr hρx0.le) hinv_x
      ((ENNReal.ofReal_lt_ofReal_iff hρx0).mpr (hrx1.trans hrxρ))).circleLaurentCoeff_eq
      (hinv_x.trans hrx1) ((ENNReal.ofReal_lt_ofReal_iff hρx0).mpr hrxρ) j
  have hfin_r : ∀ r_x ∈ Set.Ioo (1 : ℝ) ρ_x, ∀ r_y ∈ Set.Ioo (1 : ℝ) ρ_y, ∀ N : ℕ,
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
          ‖a p q‖ ^ 2 * r_x ^ (2 * p) * r_y ^ (2 * q) ≤ M ^ 2 := by
    intro r_x hrx r_y hry N
    have hrx0 : 0 < r_x := zero_lt_one.trans hrx.1
    have hry0 : 0 < r_y := zero_lt_one.trans hry.1
    let F_r : ℝ → ℝ → ℂ := fun θ φ ↦ F (circleMap 0 r_x θ) (circleMap 0 r_y φ)
    have hFr_cont : Continuous (Function.uncurry F_r) := hF_diff.continuousOn.comp_continuous
        (Continuous.prodMk ((continuous_circleMap 0 r_x).comp continuous_fst)
          ((continuous_circleMap 0 r_y).comp continuous_snd)) fun p ↦
        ⟨sphere_subset_openAnnulus (hinv_x.trans hrx.1) hrx.2 (circleMap_mem_sphere 0 hrx0.le p.1),
         sphere_subset_openAnnulus (hinv_y.trans hry.1) hry.2 (circleMap_mem_sphere 0 hry0.le p.2)⟩
    have hbessel := bessel_torus_finset F_r hFr_cont M
      (fun θ φ ↦ hgBdd _ (hmaps_x (sphere_subset_openAnnulus (hinv_x.trans hrx.1) hrx.2
          (circleMap_mem_sphere 0 hrx0.le θ)))
        _ (hmaps_y (sphere_subset_openAnnulus (hinv_y.trans hry.1) hry.2
          (circleMap_mem_sphere 0 hry0.le φ))))
      (Finset.image Int.ofNat (Finset.range (N + 1)))
      (Finset.image Int.ofNat (Finset.range (N + 1)))
    have hsum_img : ∀ (t : Finset ℕ) (φ : ℤ → ℝ), (∑ x ∈ t.image Int.ofNat, φ x) = ∑ m ∈ t, φ m :=
      fun t φ ↦ Finset.sum_image fun m _ n _ hmn ↦ Int.ofNat.inj hmn
    simp_rw [hsum_img] at hbessel
    refine le_trans (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ le_of_eq ?_) hbessel
    have hinner : ∀ θ : ℝ, (2 * Real.pi : ℂ)⁻¹ *
          ∫ φ in (0 : ℝ)..2 * Real.pi, F_r θ φ * Complex.exp (-((q : ℤ) : ℂ) * φ * Complex.I) =
        TauCeti.circleLaurentCoeff (fun ω ↦ F (circleMap 0 r_x θ) ω) 0 r_y (q : ℤ) *
          (r_y : ℂ) ^ (q : ℤ) := fun θ ↦
      (circleLaurentCoeff_mul_zpow_eq (G := fun ω ↦ F (circleMap 0 r_x θ) ω) hry0 (q : ℤ)).symm
    have houter : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ((2 * Real.pi : ℂ)⁻¹ *
              ∫ φ in (0 : ℝ)..2 * Real.pi, F_r θ φ * Complex.exp (-((q : ℤ) : ℂ) * φ * Complex.I)) *
            Complex.exp (-((p : ℤ) : ℂ) * θ * Complex.I) =
        a (p : ℤ) (q : ℤ) * (r_x : ℂ) ^ (p : ℤ) * (r_y : ℂ) ^ (q : ℤ) := by
      simp_rw [hinner]
      have hpull : (∫ θ in (0 : ℝ)..2 * Real.pi,
            TauCeti.circleLaurentCoeff (fun ω ↦ F (circleMap 0 r_x θ) ω) 0 r_y (q : ℤ) *
              (r_y : ℂ) ^ (q : ℤ) * Complex.exp (-((p : ℤ) : ℂ) * θ * Complex.I)) =
          (∫ θ in (0 : ℝ)..2 * Real.pi,
            TauCeti.circleLaurentCoeff (fun ω ↦ F (circleMap 0 r_x θ) ω) 0 r_y (q : ℤ) *
              Complex.exp (-((p : ℤ) : ℂ) * θ * Complex.I)) * (r_y : ℂ) ^ (q : ℤ) := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun θ _ ↦ by ring
      rw [hpull, ← mul_assoc, ← circleLaurentCoeff_mul_zpow_eq
          (G := fun ζ ↦ TauCeti.circleLaurentCoeff (F ζ) 0 r_y (q : ℤ)) hrx0 (p : ℤ),
        ha_eq_r r_x hrx r_y hry (p : ℤ) (q : ℤ)]
    rw [houter]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrx0.le,
      Real.norm_of_nonneg hry0.le, zpow_natCast, mul_pow, ← pow_mul, mul_comm p 2, mul_comm q 2]
  have hfin_rx : ∀ r_y ∈ Set.Ioo (1 : ℝ) ρ_y, ∀ N : ℕ,
      ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ‖a p q‖ ^ 2 * ρ_x ^ (2 * p) * r_y ^ (2 * q) ≤ M ^ 2 := fun r_y hry N ↦
    le_of_tendsto ((continuous_finset_sum' (Finset.range (N + 1)) fun p _ ↦
        continuous_finset_sum' (Finset.range (N + 1)) fun q _ ↦
          (continuous_const.mul (continuous_pow (2 * p))).mul
            continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hρx) fun r_x hrx ↦ hfin_r r_x hrx r_y hry N)
  have hfin_ρ : ∀ N : ℕ, ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1),
        ‖a p q‖ ^ 2 * ρ_x ^ (2 * p) * ρ_y ^ (2 * q) ≤ M ^ 2 := fun N ↦
    le_of_tendsto ((continuous_finset_sum' (Finset.range (N + 1)) fun p _ ↦
        continuous_finset_sum' (Finset.range (N + 1)) fun q _ ↦
          continuous_const.mul (continuous_pow (2 * q))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hρy) fun r_y hry ↦ hfin_rx r_y hry N)
  let c : ℕ → ℕ → ℂ := fun p q ↦ (ρ_x : ℂ) ^ p * (ρ_y : ℂ) ^ q * a p q
  have hc_norm_sq : ∀ p q : ℕ, ‖c p q‖ ^ 2 = ‖a p q‖ ^ 2 * ρ_x ^ (2 * p) * ρ_y ^ (2 * q) :=
    fun p q ↦ by
      simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρx0.le,
        Real.norm_of_nonneg hρy0.le, mul_pow, ← pow_mul, mul_comm p 2, mul_comm q 2]; ring
  have hc_finset : ∀ s : Finset (ℕ × ℕ), ∑ pq ∈ s, ‖c pq.1 pq.2‖ ^ 2 ≤ M ^ 2 := by
    intro s; let N : ℕ := s.sup (fun pq ↦ max pq.1 pq.2)
    have hs_sub : s ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := fun pq hpq ↦ by
      have hle := Finset.le_sup (f := fun pq : ℕ × ℕ ↦ max pq.1 pq.2) hpq
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans hle)),
         Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right _ _).trans hle))⟩
    calc ∑ pq ∈ s, ‖c pq.1 pq.2‖ ^ 2
        ≤ ∑ pq ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ‖c pq.1 pq.2‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ p ∈ Finset.range (N + 1), ∑ q ∈ Finset.range (N + 1), ‖c p q‖ ^ 2 :=
            Finset.sum_product _ _ _
      _ ≤ M ^ 2 := by simpa only [hc_norm_sq] using hfin_ρ N
  have hc_summable : Summable (fun pq : ℕ × ℕ ↦ ‖c pq.1 pq.2‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hc_finset
  have hc_tsum : ∑' p : ℕ, ∑' q : ℕ, ‖c p q‖ ^ 2 ≤ M ^ 2 := by
    have hc_sum' : Summable (Function.uncurry fun p q ↦ ‖c p q‖ ^ 2) :=
      hc_summable.congr fun ⟨p, q⟩ ↦ rfl
    have htsum_eq : (∑' pq : ℕ × ℕ, ‖c pq.1 pq.2‖ ^ 2) = ∑' p : ℕ, ∑' q : ℕ, ‖c p q‖ ^ 2 :=
      (tsum_congr fun ⟨p, q⟩ ↦ rfl).trans
        (hc_sum'.tsum_prod' fun p ↦ hc_summable.comp_injective fun q₁ q₂ h ↦ (Prod.ext_iff.mp h).2)
    rw [← htsum_eq]; exact hc_summable.tsum_le_of_sum_le hc_finset
  let term : ℕ × ℕ → ℝ × ℝ → ℂ := fun pq p ↦
    c pq.1 pq.2 * ((chebyshevWeight pq.1 : ℝ) : ℂ) * ((chebyshevWeight pq.2 : ℝ) : ℂ) *
      ((ρ_x : ℂ) ^ (-(pq.1 : ℤ))) * ((ρ_y : ℂ) ^ (-(pq.2 : ℤ))) *
      (((Polynomial.Chebyshev.T ℝ pq.1).eval p.1 : ℝ) : ℂ) *
      (((Polynomial.Chebyshev.T ℝ pq.2).eval p.2 : ℝ) : ℂ)
  have hgeom_prod : Summable (fun pq : ℕ × ℕ ↦ (ρ_x⁻¹ ^ 2) ^ pq.1 * (ρ_y⁻¹ ^ 2) ^ pq.2) :=
    (summable_geometric_of_lt_one (sq_nonneg ρ_x⁻¹)
      (pow_lt_one₀ (inv_nonneg.mpr hρx0.le) hinv_x two_ne_zero)).mul_of_nonneg
      (summable_geometric_of_lt_one (sq_nonneg ρ_y⁻¹)
        (pow_lt_one₀ (inv_nonneg.mpr hρy0.le) hinv_y two_ne_zero))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  let u_bound : ℕ × ℕ → ℝ := fun pq ↦
    2 * (‖c pq.1 pq.2‖ ^ 2 + (ρ_x⁻¹ ^ 2) ^ pq.1 * (ρ_y⁻¹ ^ 2) ^ pq.2)
  have hu_bound : Summable u_bound := (hc_summable.add hgeom_prod).mul_left 2
  have hterm_le : ∀ pq : ℕ × ℕ, ∀ p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
      ‖term pq p‖ ≤ u_bound pq := by
    intro pq p hp
    have hwnn1 := chebyshevWeight_nonneg pq.1; have hwnn2 := chebyshevWeight_nonneg pq.2
    have hnormT : ‖term pq p‖ ≤ 4 * ‖c pq.1 pq.2‖ * (ρ_x⁻¹ ^ pq.1 * ρ_y⁻¹ ^ pq.2) := by
      simp only [term, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        zpow_neg, zpow_natCast, abs_of_nonneg hwnn1, abs_of_nonneg hwnn2,
        abs_of_nonneg hρx0.le, abs_of_nonneg hρy0.le]
      calc ‖c pq.1 pq.2‖ * chebyshevWeight pq.1 * chebyshevWeight pq.2 *
            (ρ_x ^ pq.1)⁻¹ * (ρ_y ^ pq.2)⁻¹ * |(Polynomial.Chebyshev.T ℝ pq.1).eval p.1| *
            |(Polynomial.Chebyshev.T ℝ pq.2).eval p.2|
          ≤ ‖c pq.1 pq.2‖ * 2 * 2 * (ρ_x ^ pq.1)⁻¹ * (ρ_y ^ pq.2)⁻¹ * 1 * 1 := by
              have hw1 := chebyshevWeight_le_two pq.1; have hw2 := chebyshevWeight_le_two pq.2
              have hTx := abs_eval_T_real_le_one pq.1 hp.1
              have hTy := abs_eval_T_real_le_one pq.2 hp.2
              gcongr
        _ = 4 * ‖c pq.1 pq.2‖ * (ρ_x⁻¹ ^ pq.1 * ρ_y⁻¹ ^ pq.2) := by rw [inv_pow, inv_pow]; ring
    have hamgm : 2 * ‖c pq.1 pq.2‖ * (ρ_x⁻¹ ^ pq.1 * ρ_y⁻¹ ^ pq.2) ≤
        ‖c pq.1 pq.2‖ ^ 2 + (ρ_x⁻¹ ^ 2) ^ pq.1 * (ρ_y⁻¹ ^ 2) ^ pq.2 := by
      have hsq : (‖c pq.1 pq.2‖ - ρ_x⁻¹ ^ pq.1 * ρ_y⁻¹ ^ pq.2) ^ 2 ≥ 0 := sq_nonneg _
      have hpow_eq : (ρ_x⁻¹ ^ pq.1 * ρ_y⁻¹ ^ pq.2) ^ 2 =
          (ρ_x⁻¹ ^ 2) ^ pq.1 * (ρ_y⁻¹ ^ 2) ^ pq.2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm pq.1 2, mul_comm pq.2 2, pow_mul, pow_mul]
      linarith
    dsimp only [u_bound]; linarith
  have hhasSum : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun pq : ℕ × ℕ ↦ term pq (x, y)) (g x y) := by
    intro x hx y hy
    have hT_summable : Summable (fun pq : ℕ × ℕ ↦ term pq (x, y)) :=
      Summable.of_norm_bounded hu_bound fun pq ↦ hterm_le pq (x, y) ⟨hx, hy⟩
    have hx_mem : (x : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := ⟨x, hx, rfl⟩
    rw [← Complex.image_joukowsky_sphere_one] at hx_mem
    obtain ⟨ζ, hζ_sph, hζx⟩ := hx_mem
    have hy_mem : (y : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := ⟨y, hy, rfl⟩
    rw [← Complex.image_joukowsky_sphere_one] at hy_mem
    obtain ⟨ω, hω_sph, hωy⟩ := hy_mem
    have hT_eq_a : ∀ p q : ℕ, term (p, q) (x, y) = a p q * ((chebyshevWeight p : ℝ) : ℂ) *
        ((chebyshevWeight q : ℝ) : ℂ) * (Polynomial.Chebyshev.T ℂ p).eval (Complex.joukowsky ζ) *
        (Polynomial.Chebyshev.T ℂ q).eval (Complex.joukowsky ω) := fun p q ↦ by
      have hpx : (ρ_x : ℂ) ^ p * (ρ_x : ℂ) ^ (-(p : ℤ)) = 1 := by
        rw [← zpow_natCast (ρ_x : ℂ) p, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hρx0.ne'),
          add_neg_cancel, zpow_zero]
      have hqy : (ρ_y : ℂ) ^ q * (ρ_y : ℂ) ^ (-(q : ℤ)) = 1 := by
        rw [← zpow_natCast (ρ_y : ℂ) q, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hρy0.ne'),
          add_neg_cancel, zpow_zero]
      simp only [term, c]
      rw [Polynomial.Chebyshev.complex_ofReal_eval_T, Polynomial.Chebyshev.complex_ofReal_eval_T,
        ← hζx, ← hωy]
      linear_combination (a p q * ((chebyshevWeight p : ℝ) : ℂ) * ((chebyshevWeight q : ℝ) : ℂ) *
        (Polynomial.Chebyshev.T ℂ p).eval (Complex.joukowsky ζ) *
        (Polynomial.Chebyshev.T ℂ q).eval (Complex.joukowsky ω)) *
        ((ρ_y : ℂ) ^ q * (ρ_y : ℂ) ^ (-(q : ℤ)) * hpx + hqy)
    have hsum_q : ∀ q : ℕ, ∑' p : ℕ, term (p, q) (x, y) =
        h_coeff (q : ℤ) ζ * ((chebyshevWeight q : ℝ) : ℂ) *
          (Polynomial.Chebyshev.T ℂ q).eval (Complex.joukowsky ω) := fun q ↦ by
      obtain ⟨_, _, hcheb_x⟩ := laurent_annulus_joukowsky hρx (hh_diff (q : ℤ)) (hh_inv (q : ℤ))
      have hsum_p := (hcheb_x ζ hζ_sph).mul_right
        (((chebyshevWeight q : ℝ) : ℂ) * (Polynomial.Chebyshev.T ℂ q).eval (Complex.joukowsky ω))
      have hcongr : (fun p : ℕ ↦ TauCeti.circleLaurentCoeff (h_coeff (q : ℤ)) 0 1 p *
          ((chebyshevWeight p : ℝ) : ℂ) * (Polynomial.Chebyshev.T ℂ p).eval (Complex.joukowsky ζ) *
          (((chebyshevWeight q : ℝ) : ℂ) *
            (Polynomial.Chebyshev.T ℂ q).eval (Complex.joukowsky ω))) =
          fun p : ℕ ↦ term (p, q) (x, y) := by
        ext p; dsimp only [a] at hT_eq_a; rw [hT_eq_a p q]; ring
      rw [hcongr] at hsum_p; exact hsum_p.tsum_eq.trans (by ring)
    obtain ⟨_, _, hcheb_y⟩ := laurent_annulus_joukowsky hρy
      (hslice_y ζ (sphere_subset_openAnnulus hinv_x hρx hζ_sph))
      (fun ω _ ↦ by simp [F, Complex.joukowsky_inv])
    have hsum_F : ∑' q : ℕ, h_coeff (q : ℤ) ζ * ((chebyshevWeight q : ℝ) : ℂ) *
        (Polynomial.Chebyshev.T ℂ q).eval (Complex.joukowsky ω) = g x y :=
      (hcheb_y ω hω_sph).tsum_eq.trans (by simp only [F, hζx, hωy, hgExt x hx y hy])
    have hT_sum_uncurry : Summable (Function.uncurry fun p q ↦ term (p, q) (x, y)) :=
      hT_summable.congr fun ⟨p, q⟩ ↦ rfl
    have htsum_T : ∑' pq : ℕ × ℕ, term pq (x, y) = g x y := by
      rw [(tsum_congr fun ⟨p, q⟩ ↦ rfl :
          (∑' pq : ℕ × ℕ, term pq (x, y)) =
            ∑' pq : ℕ × ℕ, (Function.uncurry fun p q ↦ term (p, q) (x, y)) pq),
        hT_sum_uncurry.tsum_prod' fun p ↦ hT_summable.comp_injective fun q₁ q₂ h ↦
          (Prod.ext_iff.mp h).2]
      change (∑' p : ℕ, ∑' q : ℕ, term (p, q) (x, y)) = g x y
      rw [← hT_sum_uncurry.tsum_comm'
        (fun p ↦ hT_summable.comp_injective fun q₁ q₂ h ↦ (Prod.ext_iff.mp h).2)
        (fun q ↦ hT_summable.comp_injective fun p₁ p₂ h ↦ (Prod.ext_iff.mp h).1)]
      simp_rw [hsum_q]; exact hsum_F
    exact htsum_T ▸ hT_summable.hasSum
  have habs_sum : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Summable (fun pq : ℕ × ℕ ↦ ‖term pq (x, y)‖) := fun x hx y hy ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun pq ↦ hterm_le pq (x, y) ⟨hx, hy⟩) hu_bound
  have hunif : TendstoUniformlyOn
      (fun s : Finset (ℕ × ℕ) ↦ fun p : ℝ × ℝ ↦ ∑ pq ∈ s, term pq p)
      (Function.uncurry g) Filter.atTop (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (tendstoUniformlyOn_tsum hu_bound hterm_le).congr_right
      fun p hp ↦ (hhasSum p.1 hp.1 p.2 hp.2).tsum_eq
  exact ⟨c, hc_summable, hc_tsum, hhasSum, habs_sum, hunif⟩

end WeightedChebyshev

end Papers.arxiv_2607_26863
