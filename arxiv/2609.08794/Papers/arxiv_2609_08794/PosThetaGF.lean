module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08794.MarkovPrelims
public import Papers.arxiv_2609_08794.QSpecialFunctions

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Generating Functions and Persistence Formulas for $\theta > 0$

Formalizes the recursive coefficients $\alpha_n$, $c_n$, and $r_n$ and their generating-function
identities for the MA(1) process with asymmetric Laplace innovations when $\theta > 0$:

- `posAlpha`, `posC`, `posR`, `posRGF`: recursive parameters and power series $R(z)$.
- `persistenceProbStarted_of_nonneg_of_pos`, `persistenceProbStarted_of_nonpos_of_pos`:
  explicit piecewise-exponential formulas for $p_n^{\xi, y}(\theta)$ (Lemma 3.1), proved directly
  by induction from `persistenceProbStarted_succ`.
- `persistenceProb_eq_sum_posR_of_pos`: coefficient identity for $p_n^\xi(\theta)$ deduced via
  `tendsto_persistenceProbStarted_atBot_of_pos`.
- `abs_posR_le_two_pow`, `exists_pos_summable_posR`, `posRGF_eq_of_summable`, and optimal-disk
  identities: $R(z) = \xi z \, e_\theta((1 - \xi)z) / e_\theta(-\xi z)$ (Lemma 3.2).
- `persistenceGF_of_nonneg_of_pos`, `persistenceGF_of_nonpos_of_pos`, and common-disk corollaries:
  closed formulas for the started generating function $\hat{P}_{\xi, y, \theta}(z)$ (Lemma 3.3).
- `persistenceGFUncond_eq_of_summable` and optimal-disk identities: unconditional generating
  function formula $1 + z \hat{P}_{\xi, \theta}(z) = e_\theta((1 - \xi)z) / e_\theta(-\xi z)$.

## Source correspondence

Corresponds to Section 3.1 (`\label{P_x_theta_positiv}`, `\label{def_R}`, `\label{gf_pos_theta}`)
of `arXiv:2609.08794`, proving all cited generating-function and coefficient identities directly
from the Markov recursion under standard Lean axioms.

-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal

/-! ### 1. Recursive coefficients $\alpha_n$, $c_n$, $r_n$, and $R(z)$ -/

/-- Recursive exponential rate $\alpha_0 = 0$, $\alpha_{n+1} = (\alpha_n + 1)\theta$. -/
def posAlpha (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (posAlpha θ n + 1) * θ

@[simp]
lemma posAlpha_zero (θ : ℝ) : posAlpha θ 0 = 0 := by unfold posAlpha; rfl

@[simp]
lemma posAlpha_succ (θ : ℝ) (n : ℕ) : posAlpha θ (n + 1) = (posAlpha θ n + 1) * θ := by
  conv_lhs => unfold posAlpha

lemma posAlpha_one (θ : ℝ) : posAlpha θ 1 = θ := by simp

lemma posAlpha_eq_sum (θ : ℝ) (n : ℕ) :
    posAlpha θ n = ∑ i ∈ Finset.range n, θ ^ (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [posAlpha_succ, ih, add_mul, Finset.sum_mul, one_mul, Finset.sum_range_succ',
      zero_add, pow_one]
    congr 1

lemma posAlpha_add_one (θ : ℝ) (n : ℕ) : posAlpha θ n + 1 = QAnalogue.qInt θ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [posAlpha_succ, show (posAlpha θ n + 1) * θ + 1 = 1 + θ * (posAlpha θ n + 1) by ring,
      ih, ← QAnalogue.qInt_succ']

lemma posAlpha_eq_mul_qInt (θ : ℝ) (n : ℕ) : posAlpha θ n = θ * QAnalogue.qInt θ n := by
  rw [posAlpha_eq_sum, QAnalogue.qInt_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']

lemma posAlpha_eq_mul_div {θ : ℝ} (hθ : θ ≠ 1) (n : ℕ) :
    posAlpha θ n = θ * (1 - θ ^ n) / (1 - θ) := by
  rw [posAlpha_eq_mul_qInt, QCalculus.qInt_eq_one_sub_pow_div hθ, mul_div_assoc']

lemma posAlpha_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) : 0 ≤ posAlpha θ n := by
  rw [posAlpha_eq_sum]; exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hθ _

lemma posAlpha_pos {θ : ℝ} (hθ : 0 < θ) (n : ℕ) : 0 < posAlpha θ (n + 1) := by
  rw [posAlpha_eq_mul_qInt]; exact mul_pos hθ (QCalculus.qInt_pos hθ.le (Nat.succ_pos n))

/-- Coefficient $c_n = (1 - \xi)^n / [n]_\theta!$. -/
noncomputable def posC (θ ξ : ℝ) (n : ℕ) : ℝ :=
  (1 - ξ) ^ n / QAnalogue.qFactorial θ n

lemma posC_def (θ ξ : ℝ) (n : ℕ) :
    posC θ ξ n = (1 - ξ) ^ n / QAnalogue.qFactorial θ n := by unfold posC; rfl

@[simp]
lemma posC_zero (θ ξ : ℝ) : posC θ ξ 0 = 1 := by simp [posC_def]

@[simp]
lemma posC_one (θ ξ : ℝ) : posC θ ξ 1 = 1 - ξ := by simp [posC_def]

lemma posC_succ (θ ξ : ℝ) (n : ℕ) :
    posC θ ξ (n + 1) = posC θ ξ n * (1 - ξ) / (posAlpha θ n + 1) := by
  rw [posC_def, posC_def, pow_succ, QAnalogue.qFactorial_succ, posAlpha_add_one]; ring

lemma posC_nonneg {θ ξ : ℝ} (hθ : 0 ≤ θ) (hξ1 : ξ ≤ 1) (n : ℕ) : 0 ≤ posC θ ξ n :=
  posC_def θ ξ n ▸ div_nonneg (pow_nonneg (sub_nonneg.mpr hξ1) n)
    (QCalculus.qFactorial_pos hθ n).le

/-- Recursive coefficients $r_n$ for the negative-half-line persistence formula, with
$r_0 = 0$, $r_1 = \xi$, and
$r_n = \xi c_{n-1} - \sum_{j=1}^{n-1} (-\xi)^j r_{n-j} / [j]_\theta!$ for $n \ge 2$. -/
noncomputable def posR (θ ξ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => ξ
  | n + 2 =>
    ξ * posC θ ξ (n + 1) -
      ∑ k ∈ Finset.range (n + 1),
        (-ξ) ^ (k + 1) * posR θ ξ (n + 1 - k) / QAnalogue.qFactorial θ (k + 1)
decreasing_by omega

@[simp]
lemma posR_zero (θ ξ : ℝ) : posR θ ξ 0 = 0 := by conv_lhs => unfold posR

@[simp]
lemma posR_one (θ ξ : ℝ) : posR θ ξ 1 = ξ := by conv_lhs => unfold posR

private lemma sum_range_eq_sum_Icc {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range n, f (k + 1) = ∑ j ∈ Finset.Icc 1 n, f j :=
  Finset.sum_bij (fun k _ ↦ k + 1)
    (fun _ hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
    (fun _ _ ↦ rfl)

lemma posR_add_two (θ ξ : ℝ) (n : ℕ) :
    posR θ ξ (n + 2) =
      ξ * posC θ ξ (n + 1) -
        ∑ j ∈ Finset.Icc 1 (n + 1),
          (-ξ) ^ j * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j := by
  conv_lhs => unfold posR
  rw [← sum_range_eq_sum_Icc
    (fun j ↦ (-ξ) ^ j * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j) (n + 1)]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [show n + 2 - (k + 1) = n + 1 - k by omega]

lemma posR_succ_eq (θ ξ : ℝ) (n : ℕ) :
    posR θ ξ (n + 1) =
      ξ * posC θ ξ n -
        ∑ j ∈ Finset.Icc 1 n, (-ξ) ^ j * posR θ ξ (n + 1 - j) / QAnalogue.qFactorial θ j := by
  cases n with | zero => simp | succ m => exact posR_add_two θ ξ m

lemma posR_cauchy_coeff (θ ξ : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2),
      (-ξ) ^ j * posR θ ξ (n + 1 - j) / QAnalogue.qFactorial θ j = ξ * posC θ ξ n := by
  rw [Finset.sum_range_succ, Nat.sub_self, posR_zero, mul_zero, zero_div, add_zero,
    Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, QAnalogue.qFactorial_zero, div_one,
    show (∑ k ∈ Finset.range n,
        (-ξ) ^ (k + 1) * posR θ ξ (n + 1 - (k + 1)) / QAnalogue.qFactorial θ (k + 1)) =
      ∑ j ∈ Finset.Icc 1 n, (-ξ) ^ j * posR θ ξ (n + 1 - j) / QAnalogue.qFactorial θ j from
      sum_range_eq_sum_Icc (fun j ↦ (-ξ) ^ j * posR θ ξ (n + 1 - j) / QAnalogue.qFactorial θ j) n,
    posR_succ_eq]
  ring

@[simp]
lemma posR_zero_param (θ : ℝ) (n : ℕ) : posR θ 0 n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n _ =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [posR_add_two, zero_mul, zero_sub]
      simp only [neg_zero]
      rw [Finset.sum_eq_zero, neg_zero]
      intro j hj
      rw [zero_pow (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1), zero_mul, zero_div]

/-- Generating function $R(z) = \sum_{n=1}^\infty r_n z^n = \sum_{n=0}^\infty r_n z^n$. -/
noncomputable def posRGF (θ ξ : ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, (posR θ ξ n : ℂ) * z ^ n

lemma posRGF_def (θ ξ : ℝ) (z : ℂ) :
    posRGF θ ξ z = ∑' n : ℕ, (posR θ ξ n : ℂ) * z ^ n := by unfold posRGF; rfl

@[simp]
lemma posRGF_zero (θ ξ : ℝ) : posRGF θ ξ 0 = 0 := by
  rw [posRGF_def, tsum_eq_single 0 (fun _ hn ↦ by simp [zero_pow hn])]; simp

@[simp]
lemma posRGF_xi_zero (θ : ℝ) (z : ℂ) : posRGF θ 0 z = 0 := by simp [posRGF_def]

/-! ### 2. Lemma 3.1 (`P_x_theta_positiv`) and unconditional persistence coefficients -/

private lemma integrable_persistenceProbStarted_mul_laplace' {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (θ : ℝ) (n : ℕ) :
    Integrable (fun y ↦ persistenceProbStarted ξ θ y n * laplaceDensity ξ y) volume := by
  refine (integrable_laplaceDensity ξ).mono'
    ((measurable_persistenceProbStarted hξ0 hξ1 θ n).mul
      (measurable_laplaceDensity ξ)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg
    (mul_nonneg (persistenceProbStarted_nonneg ξ θ y n) (laplaceDensity_nonneg hξ0 hξ1 y))]
  exact mul_le_of_le_one_left (laplaceDensity_nonneg hξ0 hξ1 y)
    (persistenceProbStarted_le_one hξ0 hξ1 θ y n)

private lemma intervalIntegral_one_sub_exp_mul_exp {α : ℝ} (hα : 0 < α + 1) (a : ℝ) :
    ∫ x in a..0, (1 - Real.exp (α * x)) * Real.exp x =
      (1 - Real.exp a) - (1 - Real.exp ((α + 1) * a)) / (α + 1) := by
  have heq : (fun x : ℝ ↦ (1 - Real.exp (α * x)) * Real.exp x) =
      fun x ↦ Real.exp x - Real.exp ((α + 1) * x) := by
    ext x; rw [sub_mul, one_mul, ← Real.exp_add]; ring_nf
  have h1 : IntervalIntegrable Real.exp volume a 0 := Real.continuous_exp.intervalIntegrable a 0
  have h2 : IntervalIntegrable (fun x ↦ Real.exp ((α + 1) * x)) volume a 0 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a 0
  have hderiv : ∀ x ∈ Set.uIcc a 0,
      HasDerivAt (fun t ↦ Real.exp ((α + 1) * t) / (α + 1)) (Real.exp ((α + 1) * x)) x :=
    fun x _ ↦ by
      have hd := ((Real.hasDerivAt_exp ((α + 1) * x)).comp x
        ((hasDerivAt_id x).const_mul (α + 1))).div_const (α + 1)
      rwa [mul_one, mul_div_cancel_right₀ _ hα.ne'] at hd
  rw [heq, intervalIntegral.integral_sub h1 h2, integral_exp, Real.exp_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h2, mul_zero, Real.exp_zero, sub_div]

private lemma intervalIntegral_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf_s : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hf_sum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      rw [show (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j from
        funext fun x ↦ (Finset.sum_apply x s f).symm]
      exact IntervalIntegrable.sum s hf_s
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hf_sum, ih hf_s]

private lemma tendsto_finset_sum_local {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma persistenceProbStarted_succ_formula {θ ξ : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) (n : ℕ) :
    (∀ y : ℝ, 0 ≤ y →
      persistenceProbStarted ξ θ y (n + 1) = posC θ ξ (n + 1) * Real.exp (-posAlpha θ (n + 1) * y))
    ∧
    (∀ y : ℝ, y ≤ 0 →
      persistenceProbStarted ξ θ y (n + 1) =
        (∑ j ∈ Finset.Icc 1 (n + 1),
          (-ξ) ^ (j - 1) * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j *
            (1 - Real.exp (posAlpha θ j * y))) + posC θ ξ (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [persistenceProbStarted_one hξ0 hξ1,
        integral_laplaceDensity_Ioi_of_nonneg ξ (mul_nonneg hθ.le hy)]
      simp [posC_one]
    · rw [persistenceProbStarted_one hξ0 hξ1,
        integral_laplaceDensity_Ioi_of_nonpos ξ (mul_nonpos_of_nonneg_of_nonpos hθ.le hy)]
      simp [posC_one, posR_one]
  | succ n ih =>
    rcases ih with ⟨ih_pos, ih_neg⟩
    have ha_pos : 0 < posAlpha θ (n + 1) + 1 :=
      add_pos_of_nonneg_of_pos (posAlpha_nonneg hθ.le _) zero_lt_one
    have integral_pos_tail : ∀ a : ℝ, 0 ≤ a →
        ∫ x in Ioi a, persistenceProbStarted ξ θ x (n + 1) * laplaceDensity ξ x =
          posC θ ξ (n + 2) * Real.exp (-(posAlpha θ (n + 1) + 1) * a) := fun a ha ↦ by
      have h_eq : EqOn (fun x ↦ persistenceProbStarted ξ θ x (n + 1) * laplaceDensity ξ x)
          (fun x ↦ (posC θ ξ (n + 1) * (1 - ξ)) *
            Real.exp (-(posAlpha θ (n + 1) + 1) * x)) (Ioi a) := fun x hx ↦ by
        have hx0 : 0 < x := lt_of_le_of_lt ha hx
        dsimp only
        rw [ih_pos x hx0.le, laplaceDensity_of_pos ξ hx0, mul_mul_mul_comm, ← Real.exp_add]
        congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul,
        integral_exp_mul_Ioi (neg_lt_zero.mpr ha_pos), posC_succ θ ξ (n + 1)]
      have hne : posAlpha θ (n + 1) + 1 ≠ 0 := ha_pos.ne'
      field_simp [hne]
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [persistenceProbStarted_succ hξ0 hξ1, integral_pos_tail (θ * y) (mul_nonneg hθ.le hy)]
      congr 2; rw [posAlpha_succ θ (n + 1)]; ring
    · have ha : θ * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le hy
      rw [persistenceProbStarted_succ hξ0 hξ1]
      have hsplit : Ioi (θ * y) =ᵐ[volume] (Ioo (θ * y) 0 ∪ Ioi 0) := by
        have hdiff : Ioi (θ * y) \ {0} = Ioo (θ * y) 0 ∪ Ioi 0 := by
          ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, mem_union, mem_Ioo]
          refine ⟨fun ⟨hax, hx0⟩ ↦ (lt_or_gt_of_ne hx0).imp (fun h ↦ ⟨hax, h⟩) id, ?_⟩
          rintro (⟨hax, hx0⟩ | hx0)
          · exact ⟨hax, hx0.ne⟩
          · exact ⟨ha.trans_lt hx0, hx0.ne'⟩
        exact hdiff ▸ (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right
          (measure_singleton 0))).symm
      have hint := integrable_persistenceProbStarted_mul_laplace' hξ0 hξ1 θ (n + 1)
      have hdisj : Disjoint (Ioo (θ * y) 0) (Ioi 0) :=
        disjoint_left.mpr fun x (h1 : θ * y < x ∧ x < 0) (h2 : 0 < x) ↦ not_lt_of_gt h2 h1.2
      rw [setIntegral_congr_set hsplit,
        setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
        integral_pos_tail 0 le_rfl, mul_zero, Real.exp_zero, mul_one]
      have h_eq : EqOn (fun x ↦ persistenceProbStarted ξ θ x (n + 1) * laplaceDensity ξ x)
          (fun x ↦ (∑ j ∈ Finset.Icc 1 (n + 1),
              ξ * ((-ξ) ^ (j - 1) * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j) *
                ((1 - Real.exp (posAlpha θ j * x)) * Real.exp x)) +
            ξ * posC θ ξ (n + 1) * Real.exp x) (Ioo (θ * y) 0) := fun x hx ↦ by
        dsimp only
        rw [ih_neg x hx.2.le, laplaceDensity_of_neg ξ hx.2, add_mul, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
        · ring
      rw [setIntegral_congr_fun measurableSet_Ioo h_eq, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le ha]
      let termFn : ℕ → ℝ → ℝ := fun j x ↦
        ξ * ((-ξ) ^ (j - 1) * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j) *
          ((1 - Real.exp (posAlpha θ j * x)) * Real.exp x)
      have hint_term : ∀ j ∈ Finset.Icc 1 (n + 1),
          IntervalIntegrable (termFn j) volume (θ * y) 0 :=
        fun j _ ↦ (by continuity : Continuous (termFn j)).intervalIntegrable _ _
      have hint_sum : IntervalIntegrable (fun x ↦ ∑ j ∈ Finset.Icc 1 (n + 1), termFn j x)
          volume (θ * y) 0 := by
        rw [show (fun x ↦ ∑ j ∈ Finset.Icc 1 (n + 1), termFn j x) =
            ∑ j ∈ Finset.Icc 1 (n + 1), termFn j from
          funext fun x ↦ (Finset.sum_apply x (Finset.Icc 1 (n + 1)) termFn).symm]
        exact IntervalIntegrable.sum (Finset.Icc 1 (n + 1)) hint_term
      rw [intervalIntegral.integral_add hint_sum
          ((by continuity : Continuous _).intervalIntegrable _ _),
        intervalIntegral_finset_sum_local _ _ hint_term,
        intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
      have h_each : ∀ j ∈ Finset.Icc 1 (n + 1),
          ∫ x in θ * y..0, termFn j x =
          -((-ξ) ^ j * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j) *
              (1 - Real.exp (θ * y)) +
            ((-ξ) ^ j * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ (j + 1)) *
              (1 - Real.exp (posAlpha θ (j + 1) * y)) := fun j hj ↦ by
        have hxi : ξ * (-ξ) ^ (j - 1) = -(-ξ) ^ j := by
          calc ξ * (-ξ) ^ (j - 1) = -((-ξ) ^ (j - 1) * (-ξ)) := by ring
          _ = -(-ξ) ^ j := by rw [← pow_succ, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
        have haj : 0 < posAlpha θ j + 1 :=
          add_pos_of_nonneg_of_pos (posAlpha_nonneg hθ.le j) zero_lt_one
        dsimp only [termFn]
        rw [intervalIntegral.integral_const_mul, intervalIntegral_one_sub_exp_mul_exp haj (θ * y),
          show (posAlpha θ j + 1) * (θ * y) = posAlpha θ (j + 1) * y by rw [posAlpha_succ]; ring,
          QAnalogue.qFactorial_succ, ← posAlpha_add_one θ j]
        have hne : posAlpha θ j + 1 ≠ 0 := haj.ne'
        calc ξ * ((-ξ) ^ (j - 1) * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j) *
              ((1 - Real.exp (θ * y)) -
                (1 - Real.exp (posAlpha θ (j + 1) * y)) / (posAlpha θ j + 1))
            = (ξ * (-ξ) ^ (j - 1)) * (posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j) *
                ((1 - Real.exp (θ * y)) -
                  (1 - Real.exp (posAlpha θ (j + 1) * y)) / (posAlpha θ j + 1)) := by ring
          _ = -(-ξ) ^ j * (posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j) *
                ((1 - Real.exp (θ * y)) -
                  (1 - Real.exp (posAlpha θ (j + 1) * y)) / (posAlpha θ j + 1)) := by rw [hxi]
          _ = _ := by field_simp [hne]; ring
      rw [Finset.sum_congr rfl h_each, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hhead :
          ((∑ j ∈ Finset.Icc 1 (n + 1),
              -((-ξ) ^ j * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j)) *
              (1 - Real.exp (θ * y)) +
            ξ * posC θ ξ (n + 1) * (1 - Real.exp (θ * y))) =
          (-ξ) ^ (1 - 1) * posR θ ξ (n + 2) / QAnalogue.qFactorial θ 1 *
            (1 - Real.exp (posAlpha θ 1 * y)) := by
        have hqf1 : QAnalogue.qFactorial θ 1 = 1 := by simp
        rw [Finset.sum_neg_distrib, ← add_mul, posR_add_two θ ξ n, Nat.sub_self, pow_zero,
          one_mul, hqf1, div_one, posAlpha_one]
        ring
      have htail :
          ∑ j ∈ Finset.Icc 1 (n + 1),
            ((-ξ) ^ j * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ (j + 1)) *
              (1 - Real.exp (posAlpha θ (j + 1) * y)) =
          ∑ k ∈ Finset.Icc 2 (n + 2),
            (-ξ) ^ (k - 1) * posR θ ξ (n + 3 - k) / QAnalogue.qFactorial θ k *
              (1 - Real.exp (posAlpha θ k * y)) :=
        Finset.sum_bij (fun j _ ↦ j + 1)
          (fun _ hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
            by have := Finset.mem_Icc.mp hj; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
            by have := Finset.mem_Icc.mp hk; omega⟩, by have := Finset.mem_Icc.mp hk; omega⟩)
          fun j _ ↦ by rw [Nat.add_sub_cancel, show n + 3 - (j + 1) = n + 2 - j by omega]
      have hIcc : Finset.Icc 1 (n + 2) = insert 1 (Finset.Icc 2 (n + 2)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), show n + 1 + 2 - 1 = n + 2 by omega, ← hhead, ← htail]
      ring

/-- Lemma 3.1 (`P_x_theta_positiv`), nonnegative starting state: for $\theta > 0$,
$\xi \in [0, 1]$, $y \ge 0$, and $n \ge 1$,
$p_n^{\xi, y}(\theta) = c_n e^{-\alpha_n y}$. -/
theorem persistenceProbStarted_of_nonneg_of_pos {θ ξ y : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    persistenceProbStarted ξ θ y n = posC θ ξ n * Real.exp (-posAlpha θ n * y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact (persistenceProbStarted_succ_formula hθ hξ0 hξ1 m).1 y hy

/-- Lemma 3.1 (`P_x_theta_positiv`), nonpositive starting state: for $\theta > 0$,
$\xi \in [0, 1]$, $y \le 0$, and $n \ge 1$,
$p_n^{\xi, y}(\theta) = \sum_{j=1}^n \frac{(-\xi)^{j-1} r_{n-j+1}}{[j]_\theta!}
(1 - e^{\alpha_j y}) + c_n$. -/
theorem persistenceProbStarted_of_nonpos_of_pos {θ ξ y : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) (hy : y ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    persistenceProbStarted ξ θ y n =
      (∑ j ∈ Finset.Icc 1 n,
        (-ξ) ^ (j - 1) * posR θ ξ (n - j + 1) / QAnalogue.qFactorial θ j *
          (1 - Real.exp (posAlpha θ j * y))) + posC θ ξ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  refine ((persistenceProbStarted_succ_formula hθ hξ0 hξ1 m).2 y hy).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [show m + 2 - j = m + 1 - j + 1 by have := (Finset.mem_Icc.mp hj).2; omega]

/-- Unconditional persistence probability formula for $\theta > 0$ and $\xi \in [0, 1]$:
$p_n^\xi(\theta) = \sum_{j=1}^{n+1} \frac{(-\xi)^{j-1} r_{n+2-j}}{[j]_\theta!} + c_{n+1}$,
obtained from `tendsto_persistenceProbStarted_atBot_of_pos` and Lemma 3.1. -/
theorem persistenceProb_eq_sum_posR_of_pos {θ ξ : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) (n : ℕ) :
    persistenceProb ξ θ n =
      (∑ j ∈ Finset.Icc 1 (n + 1),
        (-ξ) ^ (j - 1) * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j) +
      posC θ ξ (n + 1) := by
  have hterm : ∀ j ∈ Finset.Icc 1 (n + 1),
      Tendsto (fun y : ℝ ↦ (-ξ) ^ (j - 1) * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j *
        (1 - Real.exp (posAlpha θ j * y)))
        atBot (𝓝 ((-ξ) ^ (j - 1) * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j)) :=
    fun j hj ↦ by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1)
      have hexp : Tendsto (fun y : ℝ ↦ Real.exp (posAlpha θ j * y)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (hk ▸ posAlpha_pos hθ k) tendsto_id)
      simpa only [sub_zero, mul_one] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul
        ((-ξ) ^ (j - 1) * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j)
  have hev : (fun y : ℝ ↦ persistenceProbStarted ξ θ y (n + 1)) =ᶠ[atBot]
      fun y : ℝ ↦ (∑ j ∈ Finset.Icc 1 (n + 1),
        (-ξ) ^ (j - 1) * posR θ ξ (n + 2 - j) / QAnalogue.qFactorial θ j *
          (1 - Real.exp (posAlpha θ j * y))) + posC θ ξ (n + 1) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
    rw [persistenceProbStarted_of_nonpos_of_pos hθ hξ0 hξ1 hy (Nat.le_add_left 1 n)]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [show n + 1 - j + 1 = n + 2 - j by have := (Finset.mem_Icc.mp hj).2; omega]
  exact tendsto_nhds_unique (tendsto_persistenceProbStarted_atBot_of_pos hξ0 hξ1 hθ n)
    (((tendsto_finset_sum_local _ _ _ hterm).add
      (tendsto_const_nhds (x := posC θ ξ (n + 1)))).congr' hev.symm)

/-! ### 3. Exponential growth bound and Lemma 3.2 (`def_R`) -/

lemma one_le_qInt_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ QAnalogue.qInt θ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [QAnalogue.qInt_succ']
  exact le_add_of_nonneg_right (mul_nonneg hθ (by
    rw [QAnalogue.qInt_def]; exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hθ i))

lemma one_le_qFactorial_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    1 ≤ QAnalogue.qFactorial θ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ]
    exact one_le_mul_of_one_le_of_one_le ih (one_le_qInt_of_nonneg hθ (Nat.succ_pos n))

/-- Uniform exponential bound $|r_n| \le 2^n$ for all $\theta \ge 0$ and $\xi \in [0, 1]$. -/
theorem abs_posR_le_two_pow {θ ξ : ℝ} (hθ : 0 ≤ θ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (n : ℕ) :
    |posR θ ξ n| ≤ (2 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · change |posR θ ξ 1| ≤ (2 : ℝ) ^ 1
      rw [posR_one, pow_one, abs_of_nonneg hξ0]; linarith
    · rw [posR_add_two]
      have hc : |ξ * posC θ ξ (m + 1)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hξ0, posC_def, abs_div,
          abs_of_pos (QCalculus.qFactorial_pos hθ (m + 1)), abs_pow,
          abs_of_nonneg (sub_nonneg.mpr hξ1)]
        have hc1 : (1 - ξ) ^ (m + 1) / QAnalogue.qFactorial θ (m + 1) ≤ 1 :=
          div_le_one_of_le₀ ((pow_le_one₀ (sub_nonneg.mpr hξ1) (by linarith)).trans
            (one_le_qFactorial_of_nonneg hθ (m + 1))) (QCalculus.qFactorial_pos hθ (m + 1)).le
        exact (mul_le_mul hξ1 hc1 (div_nonneg (pow_nonneg (sub_nonneg.mpr hξ1) _)
          (QCalculus.qFactorial_pos hθ _).le) zero_le_one).trans (one_mul 1).le
      have hsum :
          ∑ j ∈ Finset.Icc 1 (m + 1),
            |(-ξ) ^ j * posR θ ξ (m + 2 - j) / QAnalogue.qFactorial θ j| ≤
          ∑ j ∈ Finset.Icc 1 (m + 1), (2 : ℝ) ^ (m + 2 - j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg hξ0,
          abs_of_pos (QCalculus.qFactorial_pos hθ j)]
        have hnum : ξ ^ j * |posR θ ξ (m + 2 - j)| ≤ (2 : ℝ) ^ (m + 2 - j) :=
          (mul_le_mul (pow_le_one₀ hξ0 hξ1) (ih _ (by omega)) (abs_nonneg _) zero_le_one).trans
            (one_mul _).le
        exact div_le_of_le_mul₀ (QCalculus.qFactorial_pos hθ j).le (pow_nonneg (by norm_num) _)
          (hnum.trans (le_mul_of_one_le_right (pow_nonneg (by norm_num) _)
            (one_le_qFactorial_of_nonneg hθ j)))
      have hpow_sum :
          ∑ j ∈ Finset.Icc 1 (m + 1), (2 : ℝ) ^ (m + 2 - j) ≤ (2 : ℝ) ^ (m + 2) - 2 := by
        have hidx : ∑ j ∈ Finset.Icc 1 (m + 1), (2 : ℝ) ^ (m + 2 - j) =
            ∑ k ∈ Finset.Icc 1 (m + 1), (2 : ℝ) ^ k :=
          Finset.sum_bij (fun j _ ↦ m + 2 - j)
            (fun _ hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
              by have := Finset.mem_Icc.mp hj; omega⟩)
            (fun _ hj₁ _ hj₂ h ↦ by
              have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
            (fun k hk ↦ ⟨m + 2 - k, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
              by have := Finset.mem_Icc.mp hk; omega⟩, by have := Finset.mem_Icc.mp hk; omega⟩)
            (fun _ _ ↦ rfl)
        have hrange : ∑ k ∈ Finset.range (m + 2), (2 : ℝ) ^ k = (2 : ℝ) ^ (m + 2) - 1 := by
          have := geom_sum_mul (2 : ℝ) (m + 2); linarith
        have hsplit : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp), pow_zero] at hrange; linarith
      have htri := abs_sub (ξ * posC θ ξ (m + 1))
        (∑ j ∈ Finset.Icc 1 (m + 1), (-ξ) ^ j * posR θ ξ (m + 2 - j) / QAnalogue.qFactorial θ j)
      have habs := Finset.abs_sum_le_sum_abs (fun j ↦
        (-ξ) ^ j * posR θ ξ (m + 2 - j) / QAnalogue.qFactorial θ j) (Finset.Icc 1 (m + 1))
      linarith

/-- Norm summability of $r_n z^n$ for $|z| < 1/2$. -/
theorem summable_norm_posR_mul_pow {θ ξ r : ℝ} (hθ : 0 ≤ θ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    Summable fun n : ℕ ↦ ‖(posR θ ξ n : ℂ)‖ * r ^ n := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n))
    (fun n ↦ ?_) (summable_geometric_of_lt_one (mul_nonneg zero_le_two hr0) (by linarith))
  rw [Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (abs_posR_le_two_pow hθ hξ0 hξ1 n) (pow_nonneg hr0 n)

/-- Existence of a positive radius on which $\sum_n \|r_n\| r_0^n < \infty$. -/
theorem exists_pos_summable_posR {θ ξ : ℝ} (hθ : 0 ≤ θ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    ∃ r₀ > 0, Summable fun n : ℕ ↦ ‖(posR θ ξ n : ℂ)‖ * r₀ ^ n :=
  ⟨1 / 4, by norm_num, summable_norm_posR_mul_pow hθ hξ0 hξ1 (by norm_num) (by norm_num)⟩

private lemma ofReal_qFactorial (θ : ℝ) (n : ℕ) :
    ((QAnalogue.qFactorial θ n : ℝ) : ℂ) = QAnalogue.qFactorial (θ : ℂ) n := by
  simpa using QAnalogue.map_qFactorial Complex.ofRealHom θ n

private lemma norm_one_sub_mul {ξ : ℝ} (hξ1 : ξ ≤ 1) (z : ℂ) :
    ‖(1 - (ξ : ℂ)) * z‖ = (1 - ξ) * ‖z‖ := by
  rw [norm_mul, show (1 - (ξ : ℂ)) = ((1 - ξ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hξ1)]

private lemma norm_neg_ofReal_mul {ξ : ℝ} (hξ0 : 0 ≤ ξ) (z : ℂ) :
    ‖-(ξ : ℂ) * z‖ = ξ * ‖z‖ := by
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hξ0]

private lemma hasSum_qExp_of_pos {θ : ℝ} (hθ : 0 < θ) {w : ℂ}
    (hw : 1 ≤ θ ∨ ‖w‖ < (1 - θ)⁻¹) :
    HasSum (fun n : ℕ ↦ w ^ n / QAnalogue.qFactorial (θ : ℂ) n) (qExp θ w) := by
  rcases hw with h1 | hlt
  · exact hasSum_qExp_of_one_le h1 w
  · by_cases hlt1 : θ < 1
    · exact hasSum_qExp_of_lt_one hθ hlt1 hlt
    · exact hasSum_qExp_of_one_le (le_of_not_gt hlt1) w

private lemma summable_norm_qExp_of_pos {θ : ℝ} (hθ : 0 < θ) {w : ℂ}
    (hw : 1 ≤ θ ∨ ‖w‖ < (1 - θ)⁻¹) :
    Summable fun n : ℕ ↦ ‖w ^ n / QAnalogue.qFactorial (θ : ℂ) n‖ := by
  have hw' : 1 ≤ θ ∨ ‖(‖w‖ : ℂ)‖ < (1 - θ)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)] using hw
  refine (Complex.reCLM.summable (hasSum_qExp_of_pos hθ hw').summable).congr fun n ↦ ?_
  rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← ofReal_qFactorial, ← Complex.ofReal_div,
    Complex.ofReal_re, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (QCalculus.qFactorial_pos hθ.le n).le]

private lemma tsum_cauchy_product {a b : ℕ → ℂ} (ha : Summable fun n ↦ ‖a n‖)
    (hb : Summable fun n ↦ ‖b n‖) :
    Summable (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) ∧
    Summable (fun n : ℕ ↦ ‖∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2‖) ∧
    (∑' m : ℕ, a m) * (∑' k : ℕ, b k) =
      ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 := by
  let e : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ :=
    { toFun := fun x ↦ x.2.1
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨n, ⟨⟨i, j⟩, hp⟩⟩ ↦ by
        simp only [Finset.mem_antidiagonal] at hp; subst hp; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsig : Summable fun x : Σ n : ℕ, Finset.antidiagonal n ↦ a x.2.1.1 * b x.2.1.2 :=
    e.summable_iff.mpr (summable_mul_of_summable_norm ha hb)
  have hsig_norm :
      Summable fun x : Σ n : ℕ, Finset.antidiagonal n ↦ ‖a x.2.1.1‖ * ‖b x.2.1.2‖ :=
    e.summable_iff.mpr (summable_mul_of_summable_norm ha.norm hb.norm)
  have h1 : Summable fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 :=
    hsig.sigma.congr fun n ↦ by
      rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal n) fun p ↦ a p.1 * b p.2]
  have h2_aux : Summable fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, ‖a p.1‖ * ‖b p.2‖ :=
    hsig_norm.sigma.congr fun n ↦ by
      rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal n) fun p ↦ ‖a p.1‖ * ‖b p.2‖]
  have h2 : Summable fun n : ℕ ↦ ‖∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by rw [norm_mul])) h2_aux
  have h3 : (∑' m : ℕ, a m) * (∑' k : ℕ, b k) =
      ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 := by
    have he_sum : (∑' x : Σ n : ℕ, Finset.antidiagonal n, a x.2.1.1 * b x.2.1.2) =
        ∑' p : ℕ × ℕ, a p.1 * b p.2 := e.tsum_eq (fun p ↦ a p.1 * b p.2)
    rw [tsum_mul_tsum_of_summable_norm ha hb, ← he_sum,
      hsig.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    exact tsum_congr fun n ↦ by
      rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal n) fun p ↦ a p.1 * b p.2]
  exact ⟨h1, h2, h3⟩

/-- Lemma 3.2 (`def_R`), Cauchy-product identity on any common disk of absolute convergence:
$R(z) = \xi z \, e_\theta((1 - \xi)z) / e_\theta(-\xi z)$. -/
theorem posRGF_eq_of_summable {θ ξ : ℝ} (hθ : 0 < θ)
    {z : ℂ} (hR : Summable fun n : ℕ ↦ ‖(posR θ ξ n : ℂ) * z ^ n‖)
    (h1 : 1 ≤ θ ∨ ‖(1 - (ξ : ℂ)) * z‖ < (1 - θ)⁻¹)
    (h2 : 1 ≤ θ ∨ ‖(-(ξ : ℂ)) * z‖ < (1 - θ)⁻¹)
    (hne : qExp θ (-(ξ : ℂ) * z) ≠ 0) :
    posRGF θ ξ z = (ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z) := by
  let a : ℕ → ℂ := fun j ↦ (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j
  let b : ℕ → ℂ := fun k ↦ (posR θ ξ k : ℂ) * z ^ k
  obtain ⟨hca, _, hmul⟩ := tsum_cauchy_product (summable_norm_qExp_of_pos hθ h2) hR
  have hcoeff : ∀ m : ℕ,
      ∑ p ∈ Finset.antidiagonal (m + 1), a p.1 * b p.2 =
        ((ξ : ℂ) * z) * (((1 - (ξ : ℂ)) * z) ^ m / QAnalogue.qFactorial (θ : ℂ) m) := fun m ↦ by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * b j)]
    have hsub : ∀ i ∈ Finset.range (m + 2),
        a i * b (m + 1 - i) =
          ((((-ξ) ^ i * posR θ ξ (m + 1 - i) / QAnalogue.qFactorial θ i : ℝ) : ℂ) *
            z ^ (m + 1)) := fun i hi ↦ by
      rw [Finset.mem_range] at hi; dsimp only [a, b]
      calc (-(ξ : ℂ) * z) ^ i / QAnalogue.qFactorial (θ : ℂ) i *
            ((posR θ ξ (m + 1 - i) : ℂ) * z ^ (m + 1 - i))
          = ((((-ξ) ^ i * posR θ ξ (m + 1 - i) / QAnalogue.qFactorial θ i : ℝ) : ℂ)) *
              (z ^ i * z ^ (m + 1 - i)) := by push_cast [← ofReal_qFactorial]; ring
        _ = _ := by rw [← pow_add, show i + (m + 1 - i) = m + 1 by omega]
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_mul, ← Complex.ofReal_sum, posR_cauchy_coeff,
      posC_def]
    push_cast [← ofReal_qFactorial]; rw [pow_succ, mul_pow]; ring
  have heq_rhs : (∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) =
      (ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) := by
    rw [hca.tsum_eq_zero_add, show ∑ p ∈ Finset.antidiagonal 0, a p.1 * b p.2 = 0 by
        simp [a, b, posR_zero], zero_add,
      tsum_congr hcoeff, tsum_mul_left, (hasSum_qExp_of_pos hθ h1).tsum_eq]
  have hprod : qExp θ (-(ξ : ℂ) * z) * posRGF θ ξ z =
      (ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) := by
    rw [← (hasSum_qExp_of_pos hθ h2).tsum_eq, posRGF_def, hmul, heq_rhs]
  exact eq_div_of_mul_eq hne (by rw [mul_comm, hprod])

private lemma inv_one_sub_mul_pow_le_norm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (w : ℂ) (n : ℕ)
    (hw : ‖w‖ = ‖((1 - (q : ℂ)) * (q : ℂ) ^ n)⁻¹‖) : (1 - q)⁻¹ ≤ ‖w‖ := by
  rw [hw, norm_inv, norm_mul, norm_pow,
    show 1 - (q : ℂ) = ((1 - q : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hq1).le,
    Real.norm_of_nonneg hq0.le]
  exact inv_anti₀ (mul_pos (sub_pos.mpr hq1) (pow_pos hq0 n))
    (mul_le_of_le_one_right (sub_pos.mpr hq1).le (pow_le_one₀ hq0.le hq1.le))

private lemma analyticAt_qExp_of_pos {θ : ℝ} (hθ : 0 < θ) {w : ℂ}
    (hw : 1 ≤ θ ∨ ‖w‖ < (1 - θ)⁻¹) : AnalyticAt ℂ (qExp θ) w := by
  rcases hw with h1 | hlt
  · exact (differentiable_qExp_of_one_le h1).analyticAt w
  · by_cases hlt1 : θ < 1
    · exact analyticAt_qExp_of_lt_one hθ hlt1 fun n heq ↦
        not_lt_of_ge (inv_one_sub_mul_pow_le_norm hθ hlt1 w n (congrArg norm heq)) hlt
    · exact (differentiable_qExp_of_one_le (le_of_not_gt hlt1)).analyticAt w

private lemma qExp_ne_zero_of_lt_inv {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {w : ℂ}
    (hw : ‖w‖ < (1 - θ)⁻¹) : qExp θ w ≠ 0 :=
  qExp_ne_zero_of_lt_one hθ0 hθ1 fun n heq ↦
    not_lt_of_ge (inv_one_sub_mul_pow_le_norm hθ0 hθ1 w n (congrArg norm heq)) hw

private lemma qExp_ne_zero_small {θ : ℝ} (hθ : 0 < θ) {w : ℂ}
    (hw : ‖w‖ < if θ < 1 then (1 - θ)⁻¹ else 1) : qExp θ w ≠ 0 := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte] at hw; exact qExp_ne_zero_of_lt_inv hθ hlt hw
  · simp [Complex.exp_ne_zero]
  · simp only [not_lt.mpr hgt.le, ↓reduceIte] at hw
    intro hzero
    obtain ⟨n, hn⟩ := (qExp_eq_zero_iff_of_gt_one hgt w).mp hzero
    have hle := inv_one_sub_mul_pow_le_norm (inv_pos.mpr hθ) (inv_lt_one_of_one_lt₀ hgt) w n
      (by rw [hn, norm_neg])
    have h1 : 1 ≤ (1 - θ⁻¹)⁻¹ := one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt)) |>.mpr
      (by linarith [inv_pos.mpr hθ])
    linarith

private lemma hasFPowerSeriesAt_of_summable_ball {a : ℕ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsumm : ∀ z : ℂ, ‖z‖ < r₀ → Summable fun n : ℕ ↦ ‖a n‖ * ‖z‖ ^ n) :
    HasFPowerSeriesAt (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  let r : NNReal := ⟨r₀ / 2, by positivity⟩
  have hr_pos : (0 : NNReal) < r := by change (0 : ℝ) < r₀ / 2; linarith
  have hr_lt : (r : ℝ) < r₀ := by change r₀ / 2 < r₀; linarith
  have hs_r : Summable fun n : ℕ ↦ ‖a n‖ * (r : ℝ) ^ n := by
    simpa [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] using hsumm (r : ℂ) (by
      simpa [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] using hr_lt)
  have hle_rad : (r : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ (∑' k : ℕ, ‖a k‖ * (r : ℝ) ^ k) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact hs_r.le_tsum n fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg k)
  refine HasFPowerSeriesOnBall.hasFPowerSeriesAt
    ⟨hle_rad, ENNReal.coe_pos.mpr hr_pos, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
  have hy' : ‖y‖ < (r : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hy)
  have hy_summ : Summable fun n : ℕ ↦ a n * y ^ n :=
    Summable.of_norm_bounded (hsumm y (lt_trans hy' hr_lt)) fun n ↦ by rw [norm_mul, norm_pow]
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    hy_summ.hasSum

private lemma analytic_powerSeries_extension {a : ℕ → ℂ} {f : ℂ → ℂ} {r r₀ : ℝ}
    (_hr : 0 < r) (hr₀ : 0 < r₀)
    (hsumm : ∀ z : ℂ, ‖z‖ < r₀ → Summable fun n : ℕ ↦ ‖a n‖ * ‖z‖ ^ n)
    (heq_small : ∀ z : ℂ, ‖z‖ < r₀ → (∑' n : ℕ, a n * z ^ n) = f z)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) ∧ Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  let ρ₁ : ℝ := (‖z‖ + r) / 2
  let ρ₂ : ℝ := (ρ₁ + r) / 2
  have hρ₁_gt : ‖z‖ < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₂_gt : ρ₁ < ρ₂ := by dsimp [ρ₁, ρ₂]; linarith
  have hρ₂_lt : ρ₂ < r := by dsimp [ρ₁, ρ₂]; linarith
  have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg z) hρ₁_gt
  let ρ₂_nn : NNReal := ⟨ρ₂, (lt_trans hρ₁_pos hρ₂_gt).le⟩
  have hps_f :=
    (hf.differentiableOn.mono (Metric.closedBall_subset_ball hρ₂_lt)).hasFPowerSeriesOnBall
      (show (0 : NNReal) < ρ₂_nn from NNReal.coe_lt_coe.mp (lt_trans hρ₁_pos hρ₂_gt))
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, a n * w ^ n) =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with w hw
    exact heq_small w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  rw [hps_f.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_of_summable_ball hr₀ hsumm) hev.symm] at hps_f
  have hz_eb : z ∈ Metric.eball (0 : ℂ) (ρ₂_nn : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < ρ₂_nn by
      rw [← NNReal.coe_lt_coe, coe_nnNorm]; exact lt_trans hρ₁_gt hρ₂_gt)
  have hρ₁_eb : (ρ₁ : ℂ) ∈ Metric.eball (0 : ℂ) (ρ₂_nn : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (show ‖(ρ₁ : ℂ)‖ < ρ₂ by
      simpa [Complex.norm_real, Real.norm_of_nonneg hρ₁_pos.le] using hρ₂_gt))
  have hsum_z : HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero] using
      hps_f.hasSum_sub hz_eb
  have hsum_ρ₁ : HasSum (fun n : ℕ ↦ a n * (ρ₁ : ℂ) ^ n) (f ρ₁) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero] using
      hps_f.hasSum_sub hρ₁_eb
  have hnorm_sum : Summable fun n : ℕ ↦ ‖a n * z ^ n‖ := by
    have hzero := hsum_ρ₁.summable.tendsto_atTop_zero.norm
    simp only [norm_zero] at hzero
    refine Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
      (div_nonneg (norm_nonneg z) hρ₁_pos.le) ((div_lt_one hρ₁_pos).mpr hρ₁_gt)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hzero.eventually (gt_mem_nhds one_pos)] with n hn
    rw [norm_norm]
    have heq_n : ‖a n * z ^ n‖ = ‖a n * (ρ₁ : ℂ) ^ n‖ * (‖z‖ / ρ₁) ^ n := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hρ₁_pos.le, div_pow ‖z‖ ρ₁ n]
      field_simp [(pow_pos hρ₁_pos n).ne']
    rw [heq_n]
    exact mul_le_of_le_one_left (pow_nonneg (div_nonneg (norm_nonneg z) hρ₁_pos.le) n) hn.le
  exact ⟨hsum_z, hnorm_sum⟩

private noncomputable def smallDiskRadius (θ : ℝ) : ℝ :=
  min (1 / 4) (if θ < 1 then (1 - θ)⁻¹ / 2 else 1 / 2)

private lemma smallDiskRadius_pos (θ : ℝ) : 0 < smallDiskRadius θ := by
  dsimp [smallDiskRadius]
  split_ifs with h
  · have := sub_pos.mpr h; positivity
  · positivity

private lemma smallDiskRadius_lt_half (θ : ℝ) : smallDiskRadius θ < 1 / 2 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

private lemma smallDisk_hyps {θ ξ : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < smallDiskRadius θ) :
    Summable (fun n : ℕ ↦ ‖(posR θ ξ n : ℂ) * z ^ n‖) ∧
    (1 ≤ θ ∨ ‖(1 - (ξ : ℂ)) * z‖ < (1 - θ)⁻¹) ∧
    (1 ≤ θ ∨ ‖-(ξ : ℂ) * z‖ < (1 - θ)⁻¹) ∧
    qExp θ (-(ξ : ℂ) * z) ≠ 0 := by
  have hR : Summable fun n : ℕ ↦ ‖(posR θ ξ n : ℂ) * z ^ n‖ :=
    (summable_norm_posR_mul_pow hθ.le hξ0 hξ1 (norm_nonneg z)
      (lt_trans hz (smallDiskRadius_lt_half θ))).congr fun n ↦ by rw [norm_mul, norm_pow]
  have h1ξ_le : ‖(1 - (ξ : ℂ)) * z‖ ≤ ‖z‖ := by
    rw [norm_one_sub_mul hξ1]; exact mul_le_of_le_one_left (norm_nonneg z) (by linarith)
  have hξ_le : ‖-(ξ : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_neg_ofReal_mul hξ0]; exact mul_le_of_le_one_left (norm_nonneg z) hξ1
  have hbd2 : ‖z‖ < (if θ < 1 then (1 - θ)⁻¹ else 1) := by
    have hz2 := lt_of_lt_of_le hz (min_le_right _ _)
    split_ifs with h
    · simp only [h, ↓reduceIte] at hz2; linarith [inv_pos.mpr (sub_pos.mpr h)]
    · simp only [h, ↓reduceIte] at hz2; linarith
  have h1 : 1 ≤ θ ∨ ‖(1 - (ξ : ℂ)) * z‖ < (1 - θ)⁻¹ := by
    by_cases h : θ < 1
    · simp only [h, ↓reduceIte] at hbd2; exact Or.inr (lt_of_le_of_lt h1ξ_le hbd2)
    · exact Or.inl (le_of_not_gt h)
  have h2 : 1 ≤ θ ∨ ‖-(ξ : ℂ) * z‖ < (1 - θ)⁻¹ := by
    by_cases h : θ < 1
    · simp only [h, ↓reduceIte] at hbd2; exact Or.inr (lt_of_le_of_lt hξ_le hbd2)
    · exact Or.inl (le_of_not_gt h)
  exact ⟨hR, h1, h2, qExp_ne_zero_small hθ (lt_of_le_of_lt hξ_le hbd2)⟩

private lemma posRGF_eq_smallDisk {θ ξ : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < smallDiskRadius θ) :
    posRGF θ ξ z = (ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z) := by
  obtain ⟨hR, h1, h2, hne⟩ := smallDisk_hyps hθ hξ0 hξ1 hz
  exact posRGF_eq_of_summable hθ hR h1 h2 hne

/-- Lemma 3.2 (`def_R`), analytic continuation on any open disk around $0$ where
$\xi z e_\theta((1 - \xi)z) / e_\theta(-\xi z)$ is analytic. -/
theorem posRGF_eq_of_analyticOnNhd {θ ξ r : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hr : 0 < r)
    (han : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z))
      (Metric.ball 0 r))
    {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ (posR θ ξ n : ℂ) * z ^ n)
      ((ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z)) ∧
    Summable (fun n : ℕ ↦ ‖(posR θ ξ n : ℂ) * z ^ n‖) ∧
    posRGF θ ξ z = (ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z) := by
  have hext := analytic_powerSeries_extension hr (smallDiskRadius_pos θ)
    (fun w hw ↦ summable_norm_posR_mul_pow hθ.le hξ0 hξ1 (norm_nonneg w)
      (lt_trans hw (smallDiskRadius_lt_half θ)))
    (fun w hw ↦ posRGF_eq_smallDisk hθ hξ0 hξ1 hw) han hz
  exact ⟨hext.1, hext.2, hext.1.tsum_eq⟩

private lemma qExp_ne_zero_of_gt_one_ball {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) {w : ℂ}
    (hw : ‖w‖ < (ξ * (1 - θ⁻¹))⁻¹) : qExp θ (-(ξ : ℂ) * w) ≠ 0 := by
  intro hzero
  obtain ⟨n, hn⟩ := (qExp_eq_zero_iff_of_gt_one hθ _).mp hzero
  have hge := inv_one_sub_mul_pow_le_norm (inv_pos.mpr (zero_lt_one.trans hθ))
    (inv_lt_one_of_one_lt₀ hθ) (-(ξ : ℂ) * w) n (by rw [hn, norm_neg])
  have hlt : ‖-(ξ : ℂ) * w‖ < (1 - θ⁻¹)⁻¹ := by
    rw [norm_neg_ofReal_mul hξ0.le]
    have hmul := mul_lt_mul_of_pos_left hw hξ0
    rwa [mul_inv, mul_inv_cancel_left₀ hξ0.ne'] at hmul
  exact not_lt_of_ge hge hlt

private lemma analyticOnNhd_qExp_lt_one_prod {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ1 : ξ < 1) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ qExp θ ((1 - (ξ : ℂ)) * w) * qExp θ⁻¹ ((ξ : ℂ) * w))
      (Metric.ball 0 ((1 - ξ) * (1 - θ))⁻¹) := fun w hw ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hw_arg : ‖(1 - (ξ : ℂ)) * w‖ < (1 - θ)⁻¹ := by
    rw [norm_one_sub_mul hξ1.le]
    have hmul := mul_lt_mul_of_pos_left hw (sub_pos.mpr hξ1)
    rwa [mul_inv, mul_inv_cancel_left₀ (sub_pos.mpr hξ1).ne'] at hmul
  exact ((analyticAt_qExp_of_pos hθ0 (Or.inr hw_arg)).comp
    (analyticAt_const.mul analyticAt_id)).mul
    (((differentiable_qExp_of_gt_one ((one_lt_inv₀ hθ0).mpr hθ1)).comp
      (differentiable_id.const_mul (ξ : ℂ))).analyticAt w)

private lemma analyticOnNhd_qExp_gt_one_div {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ qExp θ ((1 - (ξ : ℂ)) * w) / qExp θ (-(ξ : ℂ) * w))
      (Metric.ball 0 (ξ * (1 - θ⁻¹))⁻¹) := fun w hw ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact (((differentiable_qExp_of_gt_one hθ).comp
      (differentiable_id.const_mul (1 - (ξ : ℂ)))).analyticAt w).div
    (((differentiable_qExp_of_gt_one hθ).comp
      (differentiable_id.const_mul (-(ξ : ℂ)))).analyticAt w)
    (qExp_ne_zero_of_gt_one_ball hθ hξ0 hw)

/-- Lemma 3.2 (`def_R`) for $0 < \theta < 1$, $\xi \in [0, 1)$ on the full optimal disk
$|z| < ((1 - \xi)(1 - \theta))^{-1}$. -/
theorem posRGF_eq_of_lt_one {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    {z : ℂ} (hz : ‖z‖ < ((1 - ξ) * (1 - θ))⁻¹) :
    HasSum (fun n : ℕ ↦ (posR θ ξ n : ℂ) * z ^ n)
      ((ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) * qExp θ⁻¹ ((ξ : ℂ) * z)) ∧
    Summable (fun n : ℕ ↦ ‖(posR θ ξ n : ℂ) * z ^ n‖) ∧
    posRGF θ ξ z = (ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) * qExp θ⁻¹ ((ξ : ℂ) * z) := by
  let f : ℂ → ℂ := fun w ↦ (ξ : ℂ) * w * qExp θ ((1 - (ξ : ℂ)) * w) * qExp θ⁻¹ ((ξ : ℂ) * w)
  have han : AnalyticOnNhd ℂ f (Metric.ball 0 ((1 - ξ) * (1 - θ))⁻¹) := fun w hw ↦ by
    rw [show f = fun u ↦ ((ξ : ℂ) * u) * (qExp θ ((1 - (ξ : ℂ)) * u) * qExp θ⁻¹ ((ξ : ℂ) * u))
      from funext fun u ↦ by dsimp [f]; ring]
    exact (analyticAt_const.mul analyticAt_id).mul
      (analyticOnNhd_qExp_lt_one_prod hθ0 hθ1 hξ1 w hw)
  have heq_f : ∀ w : ℂ, ‖w‖ < smallDiskRadius θ → posRGF θ ξ w = f w := fun w hw ↦ by
    rw [posRGF_eq_smallDisk hθ0 hξ0 hξ1.le hw]; dsimp only [f]
    rw [div_eq_mul_inv, qExp_eq_inv_qExp_inv hθ0 (-(ξ : ℂ) * w), inv_inv, neg_mul, neg_neg]
  have hext := analytic_powerSeries_extension
    (inv_pos.mpr (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1))) (smallDiskRadius_pos θ)
    (fun w hw ↦ summable_norm_posR_mul_pow hθ0.le hξ0 hξ1.le (norm_nonneg w)
      (lt_trans hw (smallDiskRadius_lt_half θ)))
    heq_f han hz
  exact ⟨hext.1, hext.2, hext.1.tsum_eq⟩

/-- Lemma 3.2 (`def_R`) for $0 < \theta < 1$ and $\xi = 1$ on all of $\mathbb{C}$:
$R(z) = z \, e_{\theta^{-1}}(z)$. -/
theorem posRGF_eq_of_lt_one_xi_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (posR θ 1 n : ℂ) * z ^ n) (z * qExp θ⁻¹ z) ∧
    Summable (fun n : ℕ ↦ ‖(posR θ 1 n : ℂ) * z ^ n‖) ∧
    posRGF θ 1 z = z * qExp θ⁻¹ z := by
  let f : ℂ → ℂ := fun w ↦ w * qExp θ⁻¹ w
  have han : AnalyticOnNhd ℂ f (Metric.ball 0 (‖z‖ + 1)) := fun w _ ↦
    analyticAt_id.mul ((differentiable_qExp_of_gt_one ((one_lt_inv₀ hθ0).mpr hθ1)).analyticAt w)
  have heq_f : ∀ w : ℂ, ‖w‖ < smallDiskRadius θ → posRGF θ 1 w = f w := fun w hw ↦ by
    rw [posRGF_eq_smallDisk hθ0 zero_le_one le_rfl hw]
    simp [f, div_eq_mul_inv, qExp_eq_inv_qExp_inv hθ0 (-w)]
  have hext := analytic_powerSeries_extension (by positivity) (smallDiskRadius_pos θ)
    (fun w hw ↦ summable_norm_posR_mul_pow hθ0.le zero_le_one le_rfl (norm_nonneg w)
      (lt_trans hw (smallDiskRadius_lt_half θ)))
    heq_f han (by linarith [norm_nonneg z])
  exact ⟨hext.1, hext.2, hext.1.tsum_eq⟩

/-- Lemma 3.2 (`def_R`) for $\theta = 1$ and $\xi \in [0, 1]$ on all of $\mathbb{C}$:
$R(z) = \xi z e^z$. -/
theorem posRGF_eq_of_one {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (posR 1 ξ n : ℂ) * z ^ n) ((ξ : ℂ) * z * Complex.exp z) ∧
    Summable (fun n : ℕ ↦ ‖(posR 1 ξ n : ℂ) * z ^ n‖) ∧
    posRGF 1 ξ z = (ξ : ℂ) * z * Complex.exp z := by
  have h1 : ∀ u : ℂ, (ξ : ℂ) * u * qExp 1 ((1 - (ξ : ℂ)) * u) / qExp 1 (-(ξ : ℂ) * u) =
      (ξ : ℂ) * u * Complex.exp u := fun u ↦ by
    rw [qExp_one, qExp_one, div_eq_mul_inv, ← Complex.exp_neg, mul_assoc ((ξ : ℂ) * u),
      ← Complex.exp_add]
    congr 2; ring
  have han : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (ξ : ℂ) * w * qExp 1 ((1 - (ξ : ℂ)) * w) / qExp 1 (-(ξ : ℂ) * w))
      (Metric.ball 0 (‖z‖ + 1)) := fun w _ ↦ by
    simp_rw [h1]
    exact ((differentiable_id.const_mul (ξ : ℂ)).mul Complex.differentiable_exp).analyticAt w
  have hres := posRGF_eq_of_analyticOnNhd zero_lt_one hξ0 hξ1 (show 0 < ‖z‖ + 1 by positivity) han
    (by linarith [norm_nonneg z])
  rwa [h1 z] at hres

/-- Lemma 3.2 (`def_R`) for $\theta > 1$ and $\xi \in (0, 1]$ on the full optimal disk
$|z| < (\xi(1 - \theta^{-1}))^{-1}$. -/
theorem posRGF_eq_of_gt_one {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < (ξ * (1 - θ⁻¹))⁻¹) :
    HasSum (fun n : ℕ ↦ (posR θ ξ n : ℂ) * z ^ n)
      ((ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z)) ∧
    Summable (fun n : ℕ ↦ ‖(posR θ ξ n : ℂ) * z ^ n‖) ∧
    posRGF θ ξ z = (ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z) := by
  have han : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (ξ : ℂ) * w * qExp θ ((1 - (ξ : ℂ)) * w) / qExp θ (-(ξ : ℂ) * w))
      (Metric.ball 0 (ξ * (1 - θ⁻¹))⁻¹) := fun w hw ↦ by
    rw [show (fun u : ℂ ↦ (ξ : ℂ) * u * qExp θ ((1 - (ξ : ℂ)) * u) / qExp θ (-(ξ : ℂ) * u)) =
        fun u ↦ ((ξ : ℂ) * u) * (qExp θ ((1 - (ξ : ℂ)) * u) / qExp θ (-(ξ : ℂ) * u)) from
      funext fun u ↦ by ring]
    exact (analyticAt_const.mul analyticAt_id).mul (analyticOnNhd_qExp_gt_one_div hθ hξ0 w hw)
  exact posRGF_eq_of_analyticOnNhd (zero_lt_one.trans hθ) hξ0.le hξ1
    (inv_pos.mpr (mul_pos hξ0 (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)))) han hz

/-! ### 4. Lemma 3.3 (`gf_pos_theta`) and Unconditional Generating Function -/

/-- Norm summability of the series representation of $\hat{P}_{\xi, y, \theta}(z)$ for $y \ge 0$. -/
theorem summable_norm_persistenceGF_of_nonneg {θ ξ y : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) (hy : 0 ≤ y) {z : ℂ} (hz : 1 ≤ θ ∨ ‖(1 - (ξ : ℂ)) * z‖ < (1 - θ)⁻¹) :
    Summable fun j : ℕ ↦ ‖(persistenceProbStarted ξ θ y j : ℂ) * z ^ j‖ := by
  refine (summable_norm_qExp_of_pos hθ hz).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rcases j with _ | m
  · simp [persistenceProbStarted_zero hξ0 hξ1]
  · rw [persistenceProbStarted_of_nonneg_of_pos hθ hξ0 hξ1 hy (by omega : 1 ≤ m + 1),
      norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (posC_nonneg hθ.le hξ1 _) (Real.exp_pos _).le),
      posC_def, norm_div, norm_pow, ← ofReal_qFactorial, Complex.norm_real,
      Real.norm_of_nonneg (QCalculus.qFactorial_pos hθ.le _).le,
      show ‖(1 - (ξ : ℂ)) * z‖ ^ (m + 1) = (1 - ξ) ^ (m + 1) * ‖z‖ ^ (m + 1) by
        rw [norm_one_sub_mul hξ1, mul_pow],
      mul_div_right_comm]
    have hexp_le := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (posAlpha_nonneg hθ.le (m + 1))) hy)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (div_nonneg (pow_nonneg (sub_nonneg.mpr hξ1) _) (QCalculus.qFactorial_pos hθ.le _).le)
      hexp_le) (pow_nonneg (norm_nonneg z) _)

/-- Lemma 3.3 (`gf_pos_theta`), $y \ge 0$ (in particular $y > 0$):
$\hat{P}_{\xi, y, \theta}(z) = \sum_{j=0}^\infty \frac{((1-\xi)z)^j}{[j]_\theta!}
e^{-\frac{\theta(1-\theta^j)}{1-\theta} y}$. -/
theorem persistenceGF_of_nonneg_of_pos {θ ξ y : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) (hy : 0 ≤ y) {z : ℂ} (hz : 1 ≤ θ ∨ ‖(1 - (ξ : ℂ)) * z‖ < (1 - θ)⁻¹) :
    HasSum (fun j : ℕ ↦ ((1 - (ξ : ℂ)) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
        (Real.exp (-(θ * (1 - θ ^ j) / (1 - θ)) * y) : ℂ))
      (persistenceGF ξ θ y z) ∧
    persistenceGF ξ θ y z =
      ∑' j : ℕ, ((1 - (ξ : ℂ)) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
        (Real.exp (-(θ * (1 - θ ^ j) / (1 - θ)) * y) : ℂ) := by
  have hterm : ∀ j : ℕ, (persistenceProbStarted ξ θ y j : ℂ) * z ^ j =
      ((1 - (ξ : ℂ)) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
        (Real.exp (-(θ * (1 - θ ^ j) / (1 - θ)) * y) : ℂ) := fun j ↦ by
    rcases j with _ | m
    · simp [persistenceProbStarted_zero hξ0 hξ1]
    · have hexp : -posAlpha θ (m + 1) * y = -(θ * (1 - θ ^ (m + 1)) / (1 - θ)) * y := by
        rw [posAlpha_eq_mul_div hθ1]
      rw [persistenceProbStarted_of_nonneg_of_pos hθ hξ0 hξ1 hy (by omega : 1 ≤ m + 1), hexp,
        posC_def]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
        Complex.ofReal_one, ofReal_qFactorial]
      rw [mul_pow]; ring
  have heq : persistenceGF ξ θ y z =
      ∑' j : ℕ, ((1 - (ξ : ℂ)) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
        (Real.exp (-(θ * (1 - θ ^ j) / (1 - θ)) * y) : ℂ) := by
    rw [persistenceGF_def]; exact tsum_congr hterm
  exact ⟨heq ▸
    ((summable_norm_persistenceGF_of_nonneg hθ hξ0 hξ1 hy hz).of_norm.congr hterm).hasSum, heq⟩

private lemma weighted_posR_gf_identity {θ ξ : ℝ} (hθ : 0 < θ)
    {z : ℂ} (hR : Summable fun n : ℕ ↦ ‖(posR θ ξ n : ℂ) * z ^ n‖)
    (h1 : 1 ≤ θ ∨ ‖(1 - (ξ : ℂ)) * z‖ < (1 - θ)⁻¹)
    (h2 : 1 ≤ θ ∨ ‖(-(ξ : ℂ)) * z‖ < (1 - θ)⁻¹)
    (hne : qExp θ (-(ξ : ℂ) * z) ≠ 0)
    (w : ℕ → ℂ) (hw0 : w 0 = 0) (hw : ∀ j : ℕ, ‖w j‖ ≤ 1) :
    let term : ℕ → ℂ := fun n ↦
      if n = 0 then 1
      else (∑ j ∈ Finset.Icc 1 n,
          ((-(ξ : ℂ)) ^ (j - 1) * (posR θ ξ (n - j + 1) : ℂ) /
            QAnalogue.qFactorial (θ : ℂ) j * w j) * z ^ n) +
        (posC θ ξ n : ℂ) * z ^ n
    Summable (fun n ↦ ‖term n‖) ∧
    Summable (fun j : ℕ ↦
      (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j * (1 - w j)) ∧
    HasSum term
      ((qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z)) *
        ∑' j : ℕ, (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j * (1 - w j)) := by
  intro term
  let a : ℕ → ℂ := fun m ↦ (-(ξ : ℂ) * z) ^ m / QAnalogue.qFactorial (θ : ℂ) (m + 1) * w (m + 1)
  let b : ℕ → ℂ := fun k ↦ (posR θ ξ (k + 1) : ℂ) * z ^ (k + 1)
  have ha_norm : Summable fun m ↦ ‖a m‖ := by
    refine (summable_norm_qExp_of_pos hθ h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    dsimp only [a]
    rw [norm_mul, norm_div, norm_div, ← ofReal_qFactorial, ← ofReal_qFactorial, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (QCalculus.qFactorial_pos hθ.le m).le,
      Real.norm_of_nonneg (QCalculus.qFactorial_pos hθ.le (m + 1)).le]
    have hq_le : QAnalogue.qFactorial θ m ≤ QAnalogue.qFactorial θ (m + 1) := by
      rw [QAnalogue.qFactorial_succ]
      exact le_mul_of_one_le_right (QCalculus.qFactorial_pos hθ.le m).le
        (one_le_qInt_of_nonneg hθ.le (Nat.succ_pos m))
    exact (mul_le_mul_of_nonneg_left (hw (m + 1)) (div_nonneg (norm_nonneg _)
      (QCalculus.qFactorial_pos hθ.le _).le)).trans (by
      rw [mul_one]; exact div_le_div_of_nonneg_left (norm_nonneg _)
        (QCalculus.qFactorial_pos hθ.le m) hq_le)
  obtain ⟨_, hca_norm, hmul⟩ := tsum_cauchy_product ha_norm (hR.comp_injective Nat.succ_injective)
  have hanti : ∀ m : ℕ,
      ∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2 =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          ((-(ξ : ℂ)) ^ (j - 1) * (posR θ ξ (m + 2 - j) : ℂ) /
            QAnalogue.qFactorial (θ : ℂ) j * w j) * z ^ (m + 1) := fun m ↦ by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k ↦ a i * b k)]
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun _ hi ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hi⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; dsimp only [a, b]
    rw [Nat.add_sub_cancel, show m - i + 1 = m + 2 - (i + 1) by omega, mul_pow]
    calc (-(ξ : ℂ)) ^ i * z ^ i / QAnalogue.qFactorial (θ : ℂ) (i + 1) * w (i + 1) *
          ((posR θ ξ (m + 2 - (i + 1)) : ℂ) * z ^ (m + 2 - (i + 1)))
        = (-(ξ : ℂ)) ^ i * (posR θ ξ (m + 2 - (i + 1)) : ℂ) /
            QAnalogue.qFactorial (θ : ℂ) (i + 1) * w (i + 1) *
            (z ^ i * z ^ (m + 2 - (i + 1))) := by ring
      _ = _ := by rw [← pow_add, show i + (m + 2 - (i + 1)) = m + 1 by omega]
  have hc_norm : Summable fun n : ℕ ↦ ‖(posC θ ξ n : ℂ) * z ^ n‖ :=
    (summable_norm_qExp_of_pos hθ h1).congr fun n ↦ by
      rw [posC_def, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
        ofReal_qFactorial, div_mul_eq_mul_div, ← mul_pow]
  let term₁ : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else ∑ p ∈ Finset.antidiagonal (n - 1), a p.1 * b p.2
  let term₂ : ℕ → ℂ := fun n ↦ (posC θ ξ n : ℂ) * z ^ n
  have hterm_eq : ∀ n : ℕ, term n = term₁ n + term₂ n := fun n ↦ by
    rcases n with _ | m
    · simp [term, term₁, term₂]
    · simp only [term, term₁, term₂, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hanti m]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [show m + 1 - j + 1 = m + 2 - j by have := (Finset.mem_Icc.mp hj).2; omega]
  have ht1_norm : Summable fun n : ℕ ↦ ‖term₁ n‖ :=
    (summable_nat_add_iff 1).mp (by simpa [term₁] using hca_norm)
  have hterm_norm : Summable fun n : ℕ ↦ ‖term n‖ :=
    (ht1_norm.add hc_norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ (hterm_eq n) ▸ norm_add_le _ _
  let g : ℕ → ℂ := fun j ↦ (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j
  have hg : Summable g := (hasSum_qExp_of_pos hθ h2).summable
  have hgw : Summable fun j : ℕ ↦ g j * w j :=
    ((summable_norm_qExp_of_pos hθ h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hw j)).of_norm
  have hsum_term₁ : (∑' n : ℕ, term₁ n) = (∑' m : ℕ, a m) * posRGF θ ξ z := by
    rw [ht1_norm.of_norm.tsum_eq_zero_add, show term₁ 0 = 0 from rfl, zero_add,
      show (fun m : ℕ ↦ term₁ (m + 1)) = fun m ↦ ∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2 from
        funext fun m ↦ by simp [term₁],
      ← hmul]
    congr 1
    rw [posRGF_def, hR.of_norm.tsum_eq_zero_add, posR_zero, Complex.ofReal_zero, zero_mul, zero_add]
  have hsum_term₂ : (∑' n : ℕ, term₂ n) = qExp θ ((1 - (ξ : ℂ)) * z) := by
    rw [show term₂ = fun n ↦ ((1 - (ξ : ℂ)) * z) ^ n / QAnalogue.qFactorial (θ : ℂ) n from
      funext fun n ↦ by
        dsimp only [term₂]
        rw [posC_def, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
          Complex.ofReal_one, ofReal_qFactorial, div_mul_eq_mul_div, ← mul_pow],
      (hasSum_qExp_of_pos hθ h1).tsum_eq]
  have haxz : (∑' m : ℕ, a m) * ((ξ : ℂ) * z) = -(∑' j : ℕ, g j * w j) := by
    rw [← tsum_mul_right, show (fun m : ℕ ↦ a m * ((ξ : ℂ) * z)) = fun m ↦ -(g (m + 1) * w (m + 1))
      from funext fun m ↦ by dsimp only [a, g]; rw [pow_succ]; ring,
      tsum_neg, hgw.tsum_eq_zero_add, hw0, mul_zero, zero_add]
  have hsum_term : (∑' n : ℕ, term n) =
      (qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z)) * ∑' j : ℕ, g j * (1 - w j) := by
    rw [show term = fun n ↦ term₁ n + term₂ n from funext hterm_eq,
      ht1_norm.of_norm.tsum_add hc_norm.of_norm, hsum_term₁, hsum_term₂,
      posRGF_eq_of_summable hθ hR h1 h2 hne]
    set Q : ℂ := qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z)
    have hQ : Q * qExp θ (-(ξ : ℂ) * z) = qExp θ ((1 - (ξ : ℂ)) * z) := div_mul_cancel₀ _ hne
    rw [show (∑' m : ℕ, a m) * ((ξ : ℂ) * z * qExp θ ((1 - (ξ : ℂ)) * z) /
          qExp θ (-(ξ : ℂ) * z)) = ((∑' m : ℕ, a m) * ((ξ : ℂ) * z)) * Q by
        dsimp only [Q]; ring,
      haxz, ← hQ, show (∑' j : ℕ, g j * (1 - w j)) = (∑' j : ℕ, g j) - ∑' j : ℕ, g j * w j by
        rw [← hg.tsum_sub hgw]; exact tsum_congr fun j ↦ by ring,
      (hasSum_qExp_of_pos hθ h2).tsum_eq]
    ring
  exact ⟨hterm_norm, (hg.sub hgw).congr fun j ↦ by ring, hsum_term ▸ hterm_norm.of_norm.hasSum⟩

/-- Lemma 3.3 (`gf_pos_theta`), $y \le 0$:
$\hat{P}_{\xi, y, \theta}(z) = \frac{e_\theta((1-\xi)z)}{e_\theta(-\xi z)}
\sum_{j=0}^\infty \frac{(-\xi z)^j}{[j]_\theta!} e^{\frac{\theta(1-\theta^j)}{1-\theta} y}$
on the common disk of convergence. -/
theorem persistenceGF_of_nonpos_of_pos {θ ξ y : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) (hy : y ≤ 0) {z : ℂ}
    (hR : Summable fun n : ℕ ↦ ‖(posR θ ξ n : ℂ) * z ^ n‖)
    (h1 : 1 ≤ θ ∨ ‖(1 - (ξ : ℂ)) * z‖ < (1 - θ)⁻¹)
    (h2 : 1 ≤ θ ∨ ‖(-(ξ : ℂ)) * z‖ < (1 - θ)⁻¹)
    (hne : qExp θ (-(ξ : ℂ) * z) ≠ 0) :
    Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) ∧
    Summable (fun j : ℕ ↦ (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
      (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ)) ∧
    persistenceGF ξ θ y z =
      (qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z)) *
        ∑' j : ℕ, (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
          (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ) := by
  let w : ℕ → ℂ := fun j ↦ ((1 - Real.exp (posAlpha θ j * y) : ℝ) : ℂ)
  have hw : ∀ j : ℕ, ‖w j‖ ≤ 1 := fun j ↦ by
    have hle :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (posAlpha_nonneg hθ.le j) hy)
    dsimp only [w]; rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hle)]
    linarith [Real.exp_pos (posAlpha θ j * y)]
  obtain ⟨hterm_norm, hg1w, hsum⟩ :=
    weighted_posR_gf_identity hθ hR h1 h2 hne w (by simp [w]) hw
  have hterm_eq : ∀ n : ℕ, (persistenceProbStarted ξ θ y n : ℂ) * z ^ n =
      if n = 0 then 1
      else (∑ j ∈ Finset.Icc 1 n,
          ((-(ξ : ℂ)) ^ (j - 1) * (posR θ ξ (n - j + 1) : ℂ) /
            QAnalogue.qFactorial (θ : ℂ) j * w j) * z ^ n) +
        (posC θ ξ n : ℂ) * z ^ n := fun n ↦ by
    rcases n with _ | m
    · simp [persistenceProbStarted_zero hξ0 hξ1]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [persistenceProbStarted_of_nonpos_of_pos hθ hξ0 hξ1 hy (Nat.succ_pos m)]
      simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_neg, ofReal_qFactorial, add_mul, Finset.sum_mul]
      congr 1
  have hrhs_eq : (fun j : ℕ ↦ (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j * (1 - w j)) =
      fun j : ℕ ↦ (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
        (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ) := by
    ext j; dsimp only [w]; rw [posAlpha_eq_mul_div hθ1]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring
  refine ⟨hterm_norm.congr fun n ↦ by rw [hterm_eq n], hrhs_eq ▸ hg1w, ?_⟩
  rw [persistenceGF_def, ← hrhs_eq, ← hsum.tsum_eq]
  exact tsum_congr hterm_eq

/-- Lemma 3.3 (`gf_pos_theta`), $y \le 0$ and $0 < \theta < 1$, on the common disk
$\|(1-\xi)z\| < (1-\theta)^{-1}$ and $\|-\xi z\| < (1-\theta)^{-1}$. -/
theorem persistenceGF_of_nonpos_of_lt_one {θ ξ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hy : y ≤ 0) {z : ℂ}
    (h1 : ‖(1 - (ξ : ℂ)) * z‖ < (1 - θ)⁻¹) (h2 : ‖-(ξ : ℂ) * z‖ < (1 - θ)⁻¹) :
    Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) ∧
    Summable (fun j : ℕ ↦ (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
      (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ)) ∧
    persistenceGF ξ θ y z =
      (qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z)) *
        ∑' j : ℕ, (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
          (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ) := by
  have hR : Summable fun n : ℕ ↦ ‖(posR θ ξ n : ℂ) * z ^ n‖ := by
    rcases lt_or_eq_of_le hξ1 with hlt | rfl
    · have hz : ‖z‖ < ((1 - ξ) * (1 - θ))⁻¹ := by
        rw [norm_one_sub_mul hξ1] at h1
        have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (sub_pos.mpr hlt))
        rwa [inv_mul_cancel_left₀ (sub_pos.mpr hlt).ne', ← mul_inv] at hmul
      exact (posRGF_eq_of_lt_one hθ0 hθ1 hξ0 hlt hz).2.1
    · exact (posRGF_eq_of_lt_one_xi_one hθ0 hθ1 z).2.1
  exact persistenceGF_of_nonpos_of_pos hθ0 hθ1.ne hξ0 hξ1 hy hR (Or.inr h1) (Or.inr h2)
    (qExp_ne_zero_of_lt_inv hθ0 hθ1 h2)

/-- Lemma 3.3 (`gf_pos_theta`), $y \le 0$ and $\theta > 1$, on the common disk
$\|-\xi z\| < (1 - \theta^{-1})^{-1}$. -/
theorem persistenceGF_of_nonpos_of_gt_one {θ ξ y : ℝ} (hθ : 1 < θ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hy : y ≤ 0) {z : ℂ} (h2 : ‖-(ξ : ℂ) * z‖ < (1 - θ⁻¹)⁻¹) :
    Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) ∧
    Summable (fun j : ℕ ↦ (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
      (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ)) ∧
    persistenceGF ξ θ y z =
      (qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z)) *
        ∑' j : ℕ, (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
          (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ) := by
  rcases lt_or_eq_of_le hξ0 with hpos | rfl
  · have hz : ‖z‖ < (ξ * (1 - θ⁻¹))⁻¹ := by
      rw [norm_neg_ofReal_mul hpos.le] at h2
      have hmul := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hpos)
      rwa [inv_mul_cancel_left₀ hpos.ne', ← mul_inv] at hmul
    exact persistenceGF_of_nonpos_of_pos (zero_lt_one.trans hθ) hθ.ne' hξ0 hξ1 hy
      (posRGF_eq_of_gt_one hθ hpos hξ1 hz).2.1 (Or.inl hθ.le) (Or.inl hθ.le)
      (qExp_ne_zero_of_gt_one_ball hθ hpos hz)
  · exact persistenceGF_of_nonpos_of_pos (zero_lt_one.trans hθ) hθ.ne' le_rfl hξ1 hy
      (by simp [summable_zero]) (Or.inl hθ.le) (Or.inl hθ.le) (by simp)

/-- Unconditional generating function identity on any common disk of absolute convergence:
$1 + z \hat{P}_{\xi, \theta}(z) = e_\theta((1 - \xi)z) / e_\theta(-\xi z)$. -/
theorem persistenceGFUncond_eq_of_summable {θ ξ : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {z : ℂ} (hR : Summable fun n : ℕ ↦ ‖(posR θ ξ n : ℂ) * z ^ n‖)
    (h1 : 1 ≤ θ ∨ ‖(1 - (ξ : ℂ)) * z‖ < (1 - θ)⁻¹)
    (h2 : 1 ≤ θ ∨ ‖(-(ξ : ℂ)) * z‖ < (1 - θ)⁻¹)
    (hne : qExp θ (-(ξ : ℂ) * z) ≠ 0) :
    Summable (fun n : ℕ ↦ (persistenceProb ξ θ n : ℂ) * z ^ n) ∧
    1 + z * persistenceGFUncond ξ θ z =
      qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z) := by
  let w : ℕ → ℂ := fun j ↦ if j = 0 then 0 else 1
  have hw : ∀ j : ℕ, ‖w j‖ ≤ 1 := fun j ↦ by dsimp only [w]; split_ifs <;> norm_num
  obtain ⟨hterm_norm, _, hsum⟩ := weighted_posR_gf_identity hθ hR h1 h2 hne w rfl hw
  have hterm_eq : ∀ n : ℕ,
      (if n = 0 then (1 : ℂ) else (persistenceProb ξ θ (n - 1) : ℂ) * z ^ n) =
      if n = 0 then 1
      else (∑ j ∈ Finset.Icc 1 n,
          ((-(ξ : ℂ)) ^ (j - 1) * (posR θ ξ (n - j + 1) : ℂ) /
            QAnalogue.qFactorial (θ : ℂ) j * w j) * z ^ n) +
        (posC θ ξ n : ℂ) * z ^ n := fun n ↦ by
    rcases n with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [persistenceProb_eq_sum_posR_of_pos hθ hξ0 hξ1 m]
      simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_neg, ofReal_qFactorial, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1
      have hsub : m + 2 - j = m + 1 - j + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
      simp only [w, hj0, ↓reduceIte, mul_one, hsub]
  have hterm_summ : Summable fun n : ℕ ↦
      (if n = 0 then (1 : ℂ) else (persistenceProb ξ θ (n - 1) : ℂ) * z ^ n) :=
    hterm_norm.of_norm.congr fun n ↦ (hterm_eq n).symm
  have hshift_summ : Summable fun m : ℕ ↦ (persistenceProb ξ θ m : ℂ) * z ^ (m + 1) := by
    simpa only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] using (summable_nat_add_iff 1).mpr hterm_summ
  have hp_summ : Summable fun m : ℕ ↦ (persistenceProb ξ θ m : ℂ) * z ^ m := by
    by_cases hz0 : z = 0
    · subst hz0
      exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        simp [zero_pow (Finset.mem_singleton.not.mp hm)]
    · refine (hshift_summ.mul_right z⁻¹).congr fun m ↦ ?_
      rw [pow_succ, ← mul_assoc, mul_assoc ((persistenceProb ξ θ m : ℂ) * z ^ m),
        mul_inv_cancel₀ hz0, mul_one]
  refine ⟨hp_summ, ?_⟩
  have hrhs : (∑' j : ℕ, (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j * (1 - w j)) = 1 := by
    rw [tsum_eq_single 0 (fun j hj ↦ by simp [w, hj])]; simp [w]
  have hsum_eq := hsum.tsum_eq
  rw [hrhs, mul_one] at hsum_eq
  rw [← hsum_eq]
  trans (∑' n : ℕ, if n = 0 then (1 : ℂ) else (persistenceProb ξ θ (n - 1) : ℂ) * z ^ n)
  · rw [hterm_summ.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
    congr 1
    rw [persistenceGFUncond_def, ← hp_summ.tsum_mul_left]
    exact tsum_congr fun m ↦ by rw [pow_succ']; ring
  · exact tsum_congr hterm_eq

private lemma persistenceGFUncond_eq_smallDisk {θ ξ : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) {z : ℂ} (hz : ‖z‖ < smallDiskRadius θ) :
    1 + z * persistenceGFUncond ξ θ z =
      qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z) := by
  obtain ⟨hR, h1, h2, hne⟩ := smallDisk_hyps hθ hξ0 hξ1 hz
  exact (persistenceGFUncond_eq_of_summable hθ hξ0 hξ1 hR h1 h2 hne).2

private lemma summable_norm_persistenceProb_mul_pow {θ ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun n : ℕ ↦ ‖(persistenceProb ξ θ n : ℂ)‖ * ‖w‖ ^ n :=
  (summable_geometric_of_lt_one (norm_nonneg w) hw).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg w) _)) fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (persistenceProb_nonneg ξ θ n)]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) n)
        (persistenceProb_le_one hξ0 hξ1 θ n)

/-- Analytic continuation of the unconditional generating function on any disk around $0$ where
$F(z)$ is analytic and agrees with $e_\theta((1-\xi)z) / e_\theta(-\xi z)$ near $0$. -/
theorem persistenceGFUncond_eq_of_analyticOnNhd {θ ξ r r₀ : ℝ} (hθ : 0 < θ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) (hr : 0 < r) (hr₀ : 0 < r₀) {F : ℂ → ℂ}
    (hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (hF_eq : ∀ z : ℂ, ‖z‖ < r₀ →
      F z = qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z))
    {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ (persistenceProb ξ θ n : ℂ) * z ^ n) (dslope F 0 z) ∧
    Summable (fun n : ℕ ↦ ‖(persistenceProb ξ θ n : ℂ) * z ^ n‖) ∧
    1 + z * persistenceGFUncond ξ θ z = F z := by
  let ρ₀ : ℝ := min 1 (min r₀ (smallDiskRadius θ))
  have hρ₀ : 0 < ρ₀ := lt_min zero_lt_one (lt_min hr₀ (smallDiskRadius_pos θ))
  have hF0 : F 0 = 1 := by rw [hF_eq 0 (by simpa using hr₀)]; simp
  have hps_uncond : HasFPowerSeriesAt (persistenceGFUncond ξ θ)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (persistenceProb ξ θ n : ℂ)) 0 := by
    rw [show persistenceGFUncond ξ θ = fun w ↦ ∑' n : ℕ, (persistenceProb ξ θ n : ℂ) * w ^ n from
      funext (persistenceGFUncond_def ξ θ)]
    exact hasFPowerSeriesAt_of_summable_ball zero_lt_one fun _ hw ↦
      summable_norm_persistenceProb_mul_pow hξ0 hξ1 hw
  have hderiv0 : deriv F 0 = persistenceGFUncond ξ θ 0 := by
    have hev : slope F 0 =ᶠ[𝓝[≠] 0] persistenceGFUncond ξ θ := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hρ₀),
        self_mem_nhdsWithin] with w hw hw0
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [slope_def_field, sub_zero, hF0,
        hF_eq w (lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))),
        ← persistenceGFUncond_eq_smallDisk hθ hξ0 hξ1
          (lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_right _ _)))]
      have hw' : w ≠ 0 := hw0
      field_simp [hw']; ring
    exact (hasDerivAt_iff_tendsto_slope.mpr
      ((hps_uncond.analyticAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        hev.symm)).deriv
  have hdslope_small : ∀ w : ℂ, ‖w‖ < ρ₀ →
      (∑' n : ℕ, (persistenceProb ξ θ n : ℂ) * w ^ n) = dslope F 0 w := fun w hw ↦ by
    rw [← persistenceGFUncond_def]
    by_cases hw0 : w = 0
    · subst hw0; rw [dslope_same, hderiv0]
    · rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, hF0,
        hF_eq w (lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))),
        ← persistenceGFUncond_eq_smallDisk hθ hξ0 hξ1
          (lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_right _ _)))]
      field_simp [hw0]; ring
  have hext := analytic_powerSeries_extension hr hρ₀
    (fun _ hw ↦ summable_norm_persistenceProb_mul_pow hξ0 hξ1 (lt_of_lt_of_le hw (min_le_left _ _)))
    hdslope_small (hF_an.dslope 0) hz
  refine ⟨hext.1, hext.2, ?_⟩
  rw [persistenceGFUncond_def, hext.1.tsum_eq]
  by_cases hz0 : z = 0
  · subst hz0; simp [hF0]
  · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hF0]; field_simp [hz0]; ring

/-- Unconditional generating function identity for $0 < \theta < 1$, $\xi \in [0, 1)$ on the
full dominant disk $|z| < ((1 - \xi)(1 - \theta))^{-1}$:
$1 + z \hat{P}_{\xi, \theta}(z) = e_\theta((1 - \xi)z) \, e_{\theta^{-1}}(\xi z)$. -/
theorem persistenceGFUncond_eq_of_lt_one {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) {z : ℂ} (hz : ‖z‖ < ((1 - ξ) * (1 - θ))⁻¹) :
    Summable (fun n : ℕ ↦ ‖(persistenceProb ξ θ n : ℂ) * z ^ n‖) ∧
    1 + z * persistenceGFUncond ξ θ z =
      qExp θ ((1 - (ξ : ℂ)) * z) * qExp θ⁻¹ ((ξ : ℂ) * z) := by
  let R : ℝ := ((1 - ξ) * (1 - θ))⁻¹
  have hR_pos : 0 < R := inv_pos.mpr (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1))
  have hF_eq : ∀ w : ℂ, ‖w‖ < R →
      qExp θ ((1 - (ξ : ℂ)) * w) * qExp θ⁻¹ ((ξ : ℂ) * w) =
        qExp θ ((1 - (ξ : ℂ)) * w) / qExp θ (-(ξ : ℂ) * w) := fun w _ ↦ by
    rw [div_eq_mul_inv, qExp_eq_inv_qExp_inv hθ0 (-(ξ : ℂ) * w), inv_inv, neg_mul, neg_neg]
  have hres := persistenceGFUncond_eq_of_analyticOnNhd hθ0 hξ0 hξ1.le hR_pos hR_pos
    (analyticOnNhd_qExp_lt_one_prod hθ0 hθ1 hξ1) hF_eq hz
  exact ⟨hres.2.1, hres.2.2⟩

/-- Unconditional generating function identity for $0 < \theta < 1$ and $\xi = 1$ on all of
$\mathbb{C}$: $1 + z \hat{P}_{1, \theta}(z) = e_{\theta^{-1}}(z)$. -/
theorem persistenceGFUncond_eq_of_lt_one_xi_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖(persistenceProb 1 θ n : ℂ) * z ^ n‖) ∧
    1 + z * persistenceGFUncond 1 θ z = qExp θ⁻¹ z := by
  have hres := persistenceGFUncond_eq_of_analyticOnNhd hθ0 zero_le_one le_rfl
    (r := ‖z‖ + 1) (r₀ := ‖z‖ + 1) (by positivity) (by positivity)
    (fun w _ ↦ (differentiable_qExp_of_gt_one ((one_lt_inv₀ hθ0).mpr hθ1)).analyticAt w)
    (fun w _ ↦ by simp [div_eq_mul_inv, qExp_eq_inv_qExp_inv hθ0 (-w)])
    (by linarith [norm_nonneg z])
  exact ⟨hres.2.1, hres.2.2⟩

/-- Unconditional generating function identity for $\theta > 1$, $\xi \in (0, 1]$ on the full
dominant disk $|z| < (\xi(1 - \theta^{-1}))^{-1}$:
$1 + z \hat{P}_{\xi, \theta}(z) = e_\theta((1 - \xi)z) / e_\theta(-\xi z)$. -/
theorem persistenceGFUncond_eq_of_gt_one {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < (ξ * (1 - θ⁻¹))⁻¹) :
    Summable (fun n : ℕ ↦ ‖(persistenceProb ξ θ n : ℂ) * z ^ n‖) ∧
    1 + z * persistenceGFUncond ξ θ z =
      qExp θ ((1 - (ξ : ℂ)) * z) / qExp θ (-(ξ : ℂ) * z) := by
  have hR_pos : 0 < (ξ * (1 - θ⁻¹))⁻¹ :=
    inv_pos.mpr (mul_pos hξ0 (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)))
  have hres := persistenceGFUncond_eq_of_analyticOnNhd (zero_lt_one.trans hθ) hξ0.le hξ1
    hR_pos hR_pos (analyticOnNhd_qExp_gt_one_div hθ hξ0) (fun _ _ ↦ rfl) hz
  exact ⟨hres.2.1, hres.2.2⟩

/-- Unconditional generating function identity for $\theta > 1$ and $\xi = 0$ on all of
$\mathbb{C}$: $1 + z \hat{P}_{0, \theta}(z) = e_\theta(z)$. -/
theorem persistenceGFUncond_eq_of_gt_one_xi_zero {θ : ℝ} (hθ : 1 < θ) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖(persistenceProb 0 θ n : ℂ) * z ^ n‖) ∧
    1 + z * persistenceGFUncond 0 θ z = qExp θ z := by
  have hres := persistenceGFUncond_eq_of_analyticOnNhd (zero_lt_one.trans hθ) le_rfl zero_le_one
    (r := ‖z‖ + 1) (r₀ := ‖z‖ + 1) (by positivity) (by positivity)
    (fun w _ ↦ (differentiable_qExp_of_gt_one hθ).analyticAt w) (fun w _ ↦ by simp)
    (by linarith [norm_nonneg z])
  exact ⟨hres.2.1, hres.2.2⟩

/-- Unconditional generating function identity for $\theta = 1$ and $\xi \in [0, 1]$ on all
of $\mathbb{C}$: $1 + z \hat{P}_{\xi, 1}(z) = e^z$. -/
theorem persistenceGFUncond_eq_of_one {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖(persistenceProb ξ 1 n : ℂ) * z ^ n‖) ∧
    1 + z * persistenceGFUncond ξ 1 z = Complex.exp z := by
  have hF_eq : ∀ w : ℂ, ‖w‖ < ‖z‖ + 1 →
      Complex.exp w = qExp 1 ((1 - (ξ : ℂ)) * w) / qExp 1 (-(ξ : ℂ) * w) := fun w _ ↦ by
    rw [qExp_one, qExp_one, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; ring
  have hres := persistenceGFUncond_eq_of_analyticOnNhd zero_lt_one hξ0 hξ1
    (r := ‖z‖ + 1) (r₀ := ‖z‖ + 1) (by positivity) (by positivity)
    (fun w _ ↦ Complex.differentiable_exp.analyticAt w) hF_eq (by linarith [norm_nonneg z])
  exact ⟨hres.2.1, hres.2.2⟩

end Papers.arxiv_2609_08794
