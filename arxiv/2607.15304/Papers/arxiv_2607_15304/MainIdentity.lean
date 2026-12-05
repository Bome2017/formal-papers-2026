module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bevelacqua, "From a Windowed Square
   Wave to the Hyperbolic Tangent, Even Zeta Values, and Dirichlet L-Values", arXiv:2607.15304
   (v1), https://arxiv.org/abs/2607.15304. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Papers.arxiv_2607_15304.WindowedSquareWave

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Time-Domain Evaluation, Cosine Identity, $\tanh z$, $E_1$, and $\zeta(2)$ (`arXiv:2607.15304`)

This module evaluates the total integral $\int_{-\infty}^{\infty} p(a, d, t)\,dt$ in the time
domain for $a > 0$ and $0 \le d \le 1/2$, equates it with the frequency-domain series from
`Papers.arxiv_2607_15304.WindowedSquareWave`, and derives Theorem 1 (`main_cosine_identity`),
Corollary 2 (`tanh_partial_fraction`), Corollary 3 (`cosine_sq_series`), the Fourier series of the
first Euler polynomial $E_1(2d)$, and the Basel sum $\zeta(2) = \pi^2 / 6$.

## Main declarations

- `Papers.arxiv_2607_15304.integral_windowedSquareWave_eq_Ioi`: folding the negative half-line
  onto $(0, \infty)$ via oddness of $s(t)$ almost everywhere.
- `Papers.arxiv_2607_15304.integral_windowedSquareWave_eq_period_integral`: periodization over
  $[0, 1]$ and summation of the geometric series $\sum_{n=0}^{\infty} e^{-an} = (1 - e^{-a})^{-1}$.
- `Papers.arxiv_2607_15304.integral_windowedSquareWave_time`: closed-form time-domain integral
  $\int_{-\infty}^{\infty} p(a, d, t)\,dt = \frac{2}{a}\frac{\sinh(a(1 - 4d)/4)}{\cosh(a/4)}$.
- `Papers.arxiv_2607_15304.hasSum_main_cosine_identity`,
  `Papers.arxiv_2607_15304.main_cosine_identity`: Theorem 1,
  $\frac{8z}{\pi^2}\sum_{n=0}^{\infty}\frac{\cos(2\pi(2n+1)d)}{(2n+1)^2 + 4z^2/\pi^2} =
  \frac{\sinh(z(1 - 4d))}{\cosh z}$.
- `Papers.arxiv_2607_15304.hasSum_tanh_partial_fraction`,
  `Papers.arxiv_2607_15304.tanh_partial_fraction`: Corollary 2, partial-fraction expansion of
  $\tanh z$.
- `Papers.arxiv_2607_15304.hasSum_cosine_sq_series`,
  `Papers.arxiv_2607_15304.cosine_sq_series`: Corollary 3,
  $\sum_{n=0}^{\infty}\frac{\cos(2\pi(2n+1)d)}{(2n+1)^2} = \frac{\pi^2}{8}(1 - 4d)$.
- `Papers.arxiv_2607_15304.euler_poly_one_fourier`: Fourier expansion of the first Euler
  polynomial $E_1(2d) = 2d - 1/2$.
- `Papers.arxiv_2607_15304.hasSum_odd_sq_recip`, `Papers.arxiv_2607_15304.hasSum_basel`,
  `Papers.arxiv_2607_15304.basel_sum`: odd reciprocal square sum $\pi^2 / 8$ and Basel sum
  $\zeta(2) = \pi^2 / 6$.

## Source correspondence (`main.tex`, `arXiv:2607.15304v1`)

- `\label{eq:p_even}`, `\label{eq:p_even2}`: `integral_windowedSquareWave_eq_Ioi`.
- `\label{eq:p_t2}`, `\label{eq:p_t}`:
  `integral_windowedSquareWave_eq_period_integral`.
- `\label{eq:p_t3}`, `\label{eq:p_t6}`:
  `integral_windowedSquareWave_time`.
- `\label{eq:result1}`, `\label{eq:mainidentity}`:
  `hasSum_main_cosine_identity`, `main_cosine_identity`.
- `\label{cor:tanh}`: `hasSum_tanh_partial_fraction`, `tanh_partial_fraction`.
- `\label{cor:cosseries}`, `\label{eq:equal}`: `hasSum_cosine_sq_series`, `cosine_sq_series`.
- `\label{eq:euler1}`: `euler_poly_one_fourier`.
- `\label{eq:lhopit4}`: `hasSum_odd_sq_recip`, `hasSum_basel`, `basel_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15304

open Complex Filter Function MeasureTheory Set
open scoped Topology

section TimeDomain

private lemma ae_not_half_int_shift (c : ℝ) :
    ∀ᵐ t : ℝ, Int.fract (t + c) ≠ 0 ∧ Int.fract (t + c) ≠ 1 / 2 := by
  let S₁ : Set ℝ := {t : ℝ | Int.fract (t + c) = 0}
  let S₂ : Set ℝ := {t : ℝ | Int.fract (t + c) = 1 / 2}
  have hcount : (S₁ ∪ S₂).Countable := by
    have h1 : S₁ = Set.range (fun m : ℤ ↦ (m : ℝ) - c) := by
      ext t
      simp only [S₁, mem_ofPred_eq, Int.fract_eq_zero_iff, mem_range]
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m, by linarith⟩
      · rintro ⟨m, rfl⟩; exact ⟨m, by ring⟩
    have h2 : S₂ = Set.range (fun m : ℤ ↦ 1 / 2 + (m : ℝ) - c) := by
      ext t
      simp only [S₂, mem_ofPred_eq, mem_range]
      constructor
      · intro hf
        refine ⟨⌊t + c⌋, ?_⟩
        have h := Int.fract_add_floor (t + c)
        linarith
      · rintro ⟨m, rfl⟩
        rw [show 1 / 2 + (m : ℝ) - c + c = (1 / 2 : ℝ) + (m : ℝ) by ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
    rw [h1, h2]
    exact (Set.countable_range _).union (Set.countable_range _)
  filter_upwards [Set.Countable.ae_notMem hcount volume] with t ht
  exact ⟨fun h ↦ ht (Or.inl h), fun h ↦ ht (Or.inr h)⟩

/-- Half-line folding of the time-domain integral for $a > 0$:
$\int_{-\infty}^{\infty} p(a, d, t)\,dt =
\int_0^{\infty} e^{-at}\bigl(s(t + d) + s(t - d)\bigr)\,dt$. -/
theorem integral_windowedSquareWave_eq_Ioi {a : ℝ} (ha : 0 < a) (d : ℝ) :
    (∫ t : ℝ, windowedSquareWave a d t) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * (squareWave (t + d) + squareWave (t - d)) := by
  have hint := integrable_windowedSquareWave ha d
  have hleft_eq : EqOn (windowedSquareWave a d)
      (fun t : ℝ ↦ -Real.exp (a * t) * squareWave (t - d)) (Iio (0 : ℝ)) := by
    intro t ht
    rw [windowedSquareWave_def, decayingSignum_of_neg ht]
    ring
  have hright_eq : EqOn (windowedSquareWave a d)
      (fun t : ℝ ↦ Real.exp (-a * t) * squareWave (t - d)) (Ioi (0 : ℝ)) := by
    intro t ht
    rw [windowedSquareWave_def, decayingSignum_of_nonneg (le_of_lt ht)]
    ring
  have hneg_sub : (∫ t in Iio (0 : ℝ), -Real.exp (a * t) * squareWave (t - d)) =
      ∫ u in Ioi (0 : ℝ), -Real.exp (-a * u) * squareWave (-u - d) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ -Real.exp (a * t) * squareWave (t - d)) (Iic (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext x; simp
    rw [hpre, setIntegral_congr_set Ioi_ae_eq_Ici.symm, ← setIntegral_congr_set Iio_ae_eq_Iic]
      at hcomp
    refine hcomp.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_)
    ring_nf
  have hae_odd :
      (fun u : ℝ ↦ -Real.exp (-a * u) * squareWave (-u - d)) =ᵐ[volume.restrict (Ioi 0)]
      (fun u : ℝ ↦ Real.exp (-a * u) * squareWave (u + d)) := by
    filter_upwards [ae_restrict_of_ae (ae_not_half_int_shift d)] with u ⟨h0, hh⟩
    have hneg_arg : -u - d = -(u + d) := by ring
    rw [hneg_arg, squareWave_neg_of_fract_ne h0 hh]
    ring
  have hint_pos : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * squareWave (t + d)) (Ioi 0) := by
    have h1 : Integrable (windowedSquareWave a (-d)) := integrable_windowedSquareWave ha (-d)
    refine (h1.integrableOn (s := Ioi 0)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [windowedSquareWave_def, decayingSignum_of_nonneg (le_of_lt ht), sub_neg_eq_add]
    ring
  have hint_neg : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * squareWave (t - d)) (Ioi 0) :=
    (hint.integrableOn (s := Ioi 0)).congr_fun hright_eq measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    ← setIntegral_congr_set Iio_ae_eq_Iic,
    setIntegral_congr_fun measurableSet_Iio hleft_eq, hneg_sub,
    integral_congr_ae hae_odd,
    setIntegral_congr_fun measurableSet_Ioi hright_eq,
    ← integral_add hint_pos hint_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

private lemma Ioi_zero_eq_iUnion_Ioc :
    Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
  ext t
  simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  constructor
  · intro ht
    have hceil_pos : 1 ≤ ⌈t⌉₊ := Nat.ceil_pos.mpr ht
    refine ⟨⌈t⌉₊ - 1, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hc : ⌈t⌉₊ ≤ ⌈t⌉₊ - 1 := Nat.ceil_le.mpr hle
      omega
    · have hsub : ⌈t⌉₊ - 1 + 1 = ⌈t⌉₊ := Nat.sub_add_cancel hceil_pos
      rw [hsub]
      exact Nat.le_ceil t
  · rintro ⟨n, hn0, _⟩
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

/-- Periodization of the time-domain integral for $a > 0$:
$\int_{-\infty}^{\infty} p(a, d, t)\,dt =
\frac{1}{1 - e^{-a}} \int_0^1 e^{-at}\bigl(s(t + d) + s(t - d)\bigr)\,dt$. -/
theorem integral_windowedSquareWave_eq_period_integral {a : ℝ} (ha : 0 < a) (d : ℝ) :
    (∫ t : ℝ, windowedSquareWave a d t) =
      (1 / (1 - Real.exp (-a))) *
        ∫ t in (0 : ℝ)..1, Real.exp (-a * t) * (squareWave (t + d) + squareWave (t - d)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-a * t) * (squareWave (t + d) + squareWave (t - d))
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * squareWave (t + d)) (Ioi 0) :=
      ((integrable_windowedSquareWave ha (-d)).integrableOn (s := Ioi 0)).congr_fun
        (fun t ht ↦ by
          rw [windowedSquareWave_def, decayingSignum_of_nonneg (le_of_lt ht), sub_neg_eq_add]
          ring) measurableSet_Ioi
    have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * squareWave (t - d)) (Ioi 0) :=
      ((integrable_windowedSquareWave ha d).integrableOn (s := Ioi 0)).congr_fun
        (fun t ht ↦ by
          rw [windowedSquareWave_def, decayingSignum_of_nonneg (le_of_lt ht)]
          ring) measurableSet_Ioi
    refine (h1.add h2).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp [g]
    ring
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro m n hmn
    change Disjoint (Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))
    rw [Set.disjoint_left]
    intro t hm hn
    simp only [mem_Ioc] at hm hn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    · have : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
  have hsum := hasSum_integral_iUnion (fun _ : ℕ ↦ measurableSet_Ioc) hdisj
    (by rwa [← Ioi_zero_eq_iUnion_Ioc])
  rw [← Ioi_zero_eq_iUnion_Ioc] at hsum
  have hterm : ∀ n : ℕ, (∫ t in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), g t) =
      (Real.exp (-a)) ^ n * ∫ t in (0 : ℝ)..1, g t := fun n ↦ by
    have hcomp :=
      (measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)).setIntegral_preimage_emb
        (measurableEmbedding_addRight (n : ℝ)) g (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))
    have hpre : (fun t : ℝ ↦ t + (n : ℝ)) ⁻¹' Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ) = Ioc 0 1 := by
      ext t
      simp only [mem_preimage, mem_Ioc]
      push_cast
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre, ← intervalIntegral.integral_of_le zero_le_one] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [Function.comp_apply, g]
    have hper1 : squareWave (t + (n : ℝ) + d) = squareWave (t + d) := by
      have : t + (n : ℝ) + d = t + d + ((n : ℤ) : ℝ) := by push_cast; ring
      rw [this, squareWave_add_intCast]
    have hper2 : squareWave (t + (n : ℝ) - d) = squareWave (t - d) := by
      have : t + (n : ℝ) - d = t - d + ((n : ℤ) : ℝ) := by push_cast; ring
      rw [this, squareWave_add_intCast]
    have hexp : Real.exp (-a * (t + (n : ℝ))) = (Real.exp (-a)) ^ n * Real.exp (-a * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hper1, hper2, hexp]
    ring
  simp_rw [hterm] at hsum
  have hgeom : HasSum (fun n : ℕ ↦ (Real.exp (-a)) ^ n * ∫ t in (0 : ℝ)..1, g t)
      ((1 / (1 - Real.exp (-a))) * ∫ t in (0 : ℝ)..1, g t) := by
    rw [one_div]
    exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).mul_right _
  rw [integral_windowedSquareWave_eq_Ioi ha d]
  exact hsum.unique hgeom

private lemma integral_exp_neg_mul_interval {a u v : ℝ} (ha : 0 < a) :
    (∫ t in u..v, Real.exp (-a * t)) = (Real.exp (-a * u) - Real.exp (-a * v)) / a := by
  have hd : ∀ t ∈ uIcc u v, HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x) / a)
      (Real.exp (-a * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) t :=
      ((hasDerivAt_id' t).const_mul (-a)).congr_deriv (mul_one (-a))
    exact (((Real.hasDerivAt_exp (-a * t)).comp t h1).neg.div_const a).congr_deriv
      (by field_simp [ha.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

private lemma intervalIntegral_congr_Ioo {f₁ f₂ : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (h : EqOn f₁ f₂ (Ioo u v)) :
    (∫ t in u..v, f₁ t) = ∫ t in u..v, f₂ t := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- Piecewise evaluation of the single-period integral for $a > 0$ and $0 \le d \le 1/2$:
$\int_0^1 e^{-at}\bigl(s(t + d) + s(t - d)\bigr)\,dt =
\frac{8 e^{-a/2}}{a} \sinh(a/4)\sinh(a/4 - ad)$. -/
theorem integral_period_squareWave_shift {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    (∫ t in (0 : ℝ)..1, Real.exp (-a * t) * (squareWave (t + d) + squareWave (t - d))) =
      8 * Real.exp (-a / 2) / a * Real.sinh (a / 4) * Real.sinh (a / 4 - a * d) := by
  have h1_int :
      IntervalIntegrable (fun t : ℝ ↦ Real.exp (-a * t) * squareWave (t + d)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ((integrable_windowedSquareWave ha (-d)).integrableOn (s := Ioc 0 1)).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioc
    rw [windowedSquareWave_def, decayingSignum_of_nonneg ht.1.le, sub_neg_eq_add]
    ring
  have h2_int :
      IntervalIntegrable (fun t : ℝ ↦ Real.exp (-a * t) * squareWave (t - d)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ((integrable_windowedSquareWave ha d).integrableOn (s := Ioc 0 1)).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioc
    rw [windowedSquareWave_def, decayingSignum_of_nonneg ht.1.le]
    ring
  have hmul_add : (fun t : ℝ ↦ Real.exp (-a * t) * (squareWave (t + d) + squareWave (t - d))) =
      (fun t : ℝ ↦ Real.exp (-a * t) * squareWave (t + d) +
        Real.exp (-a * t) * squareWave (t - d)) := by
    ext t; ring
  rw [hmul_add, intervalIntegral.integral_add h1_int h2_int]
  have hp1 : (∫ t in (0 : ℝ)..1, Real.exp (-a * t) * squareWave (t + d)) =
      (∫ t in (0 : ℝ)..(1 / 2 - d), Real.exp (-a * t)) -
      (∫ t in (1 / 2 - d)..(1 - d), Real.exp (-a * t)) +
      (∫ t in (1 - d)..1, Real.exp (-a * t)) := by
    have hsub1 : uIcc (0 : ℝ) (1 / 2 - d) ⊆ uIcc 0 1 := Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
    have hsub2 : uIcc (1 / 2 - d) (1 - d) ⊆ uIcc 0 1 := Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
    have hsub3 : uIcc (1 - d) 1 ⊆ uIcc 0 1 := Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
    have hs1 := h1_int.mono_set hsub1
    have hs2 := h1_int.mono_set hsub2
    have hs3 := h1_int.mono_set hsub3
    rw [← intervalIntegral.integral_add_adjacent_intervals (hs1.trans hs2) hs3]
    rw [← intervalIntegral.integral_add_adjacent_intervals hs1 hs2]
    have ha : (∫ t in (0 : ℝ)..(1 / 2 - d), Real.exp (-a * t) * squareWave (t + d)) =
        ∫ t in (0 : ℝ)..(1 / 2 - d), Real.exp (-a * t) :=
      intervalIntegral_congr_Ioo (by linarith) fun t ht ↦ by
        rw [squareWave_of_mem_Ico_half (by linarith [ht.1]) (by linarith [ht.2]), mul_one]
    have hb : (∫ t in (1 / 2 - d)..(1 - d), Real.exp (-a * t) * squareWave (t + d)) =
        -(∫ t in (1 / 2 - d)..(1 - d), Real.exp (-a * t)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral_congr_Ioo (by linarith) fun t ht ↦ by
        rw [squareWave_of_mem_Ico_one (by linarith [ht.1]) (by linarith [ht.2]), mul_neg_one]
    have hc : (∫ t in (1 - d)..1, Real.exp (-a * t) * squareWave (t + d)) =
        ∫ t in (1 - d)..1, Real.exp (-a * t) :=
      intervalIntegral_congr_Ioo (by linarith) fun t ht ↦ by
        have hper : squareWave (t + d) = squareWave (t + d - 1) := by
          conv_lhs => rw [show t + d = (t + d - 1) + (1 : ℝ) by ring]
          exact squareWave_add_one _
        rw [hper, squareWave_of_mem_Ico_half (by linarith [ht.1]) (by linarith [ht.2]), mul_one]
    rw [ha, hb, hc]
    ring
  have hp2 : (∫ t in (0 : ℝ)..1, Real.exp (-a * t) * squareWave (t - d)) =
      -(∫ t in (0 : ℝ)..d, Real.exp (-a * t)) +
      (∫ t in d..(d + 1 / 2), Real.exp (-a * t)) -
      (∫ t in (d + 1 / 2)..1, Real.exp (-a * t)) := by
    have hsub1 : uIcc (0 : ℝ) d ⊆ uIcc 0 1 := Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
    have hsub2 : uIcc d (d + 1 / 2) ⊆ uIcc 0 1 := Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
    have hsub3 : uIcc (d + 1 / 2) 1 ⊆ uIcc 0 1 := Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
      (by rw [Set.uIcc_of_le zero_le_one]; constructor <;> linarith)
    have hs1 := h2_int.mono_set hsub1
    have hs2 := h2_int.mono_set hsub2
    have hs3 := h2_int.mono_set hsub3
    rw [← intervalIntegral.integral_add_adjacent_intervals (hs1.trans hs2) hs3]
    rw [← intervalIntegral.integral_add_adjacent_intervals hs1 hs2]
    have ha : (∫ t in (0 : ℝ)..d, Real.exp (-a * t) * squareWave (t - d)) =
        -(∫ t in (0 : ℝ)..d, Real.exp (-a * t)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral_congr_Ioo hd0 fun t ht ↦ by
        have hper : squareWave (t - d) = squareWave (t - d + 1) := by
          rw [← squareWave_add_one]
        rw [hper, squareWave_of_mem_Ico_one (by linarith [ht.1]) (by linarith [ht.2]), mul_neg_one]
    have hb : (∫ t in d..(d + 1 / 2), Real.exp (-a * t) * squareWave (t - d)) =
        ∫ t in d..(d + 1 / 2), Real.exp (-a * t) :=
      intervalIntegral_congr_Ioo (by linarith) fun t ht ↦ by
        rw [squareWave_of_mem_Ico_half (by linarith [ht.1]) (by linarith [ht.2]), mul_one]
    have hc : (∫ t in (d + 1 / 2)..1, Real.exp (-a * t) * squareWave (t - d)) =
        -(∫ t in (d + 1 / 2)..1, Real.exp (-a * t)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral_congr_Ioo (by linarith) fun t ht ↦ by
        rw [squareWave_of_mem_Ico_one (by linarith [ht.1]) (by linarith [ht.2]), mul_neg_one]
    rw [ha, hb, hc]
    ring
  rw [hp1, hp2]
  simp_rw [integral_exp_neg_mul_interval ha, Real.sinh_eq]
  have he0 : Real.exp (-a * 0) = 1 := by simp
  have he1 : Real.exp (-a * 1) = Real.exp (-a) := by simp
  rw [he0, he1]
  have hexp_ident :
      (-2 * Real.exp (-a * (1 / 2 - d)) + 2 * Real.exp (-a * (1 - d)) +
        2 * Real.exp (-a * d) - 2 * Real.exp (-a * (d + 1 / 2))) =
      2 * Real.exp (-a / 2) * (Real.exp (a / 4) - Real.exp (-(a / 4))) *
        (Real.exp (a / 4 - a * d) - Real.exp (-(a / 4 - a * d))) := by
    have e1 : Real.exp (-a / 2) * Real.exp (a / 4) * Real.exp (a / 4 - a * d) =
        Real.exp (-a * d) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-a / 2) * Real.exp (a / 4) * Real.exp (-(a / 4 - a * d)) =
        Real.exp (-a * (1 / 2 - d)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-a / 2) * Real.exp (-(a / 4)) * Real.exp (a / 4 - a * d) =
        Real.exp (-a * (d + 1 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-a / 2) * Real.exp (-(a / 4)) * Real.exp (-(a / 4 - a * d)) =
        Real.exp (-a * (1 - d)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (-2 * Real.exp (-a * (1 / 2 - d)) + 2 * Real.exp (-a * (1 - d)) +
            2 * Real.exp (-a * d) - 2 * Real.exp (-a * (d + 1 / 2)))
      _ = 2 * (Real.exp (-a * d) - Real.exp (-a * (1 / 2 - d)) -
            Real.exp (-a * (d + 1 / 2)) + Real.exp (-a * (1 - d))) := by ring
      _ = 2 * (Real.exp (-a / 2) * Real.exp (a / 4) * Real.exp (a / 4 - a * d) -
            Real.exp (-a / 2) * Real.exp (a / 4) * Real.exp (-(a / 4 - a * d)) -
            Real.exp (-a / 2) * Real.exp (-(a / 4)) * Real.exp (a / 4 - a * d) +
            Real.exp (-a / 2) * Real.exp (-(a / 4)) * Real.exp (-(a / 4 - a * d))) := by
          rw [e1, e2, e3, e4]
      _ = 2 * Real.exp (-a / 2) * (Real.exp (a / 4) - Real.exp (-(a / 4))) *
            (Real.exp (a / 4 - a * d) - Real.exp (-(a / 4 - a * d))) := by ring
  have hlin :
      (1 - Real.exp (-a * (1 / 2 - d))) / a -
        (Real.exp (-a * (1 / 2 - d)) - Real.exp (-a * (1 - d))) / a +
        (Real.exp (-a * (1 - d)) - Real.exp (-a)) / a +
        (-((1 - Real.exp (-a * d)) / a) +
          (Real.exp (-a * d) - Real.exp (-a * (d + 1 / 2))) / a -
          (Real.exp (-a * (d + 1 / 2)) - Real.exp (-a)) / a) =
      (-2 * Real.exp (-a * (1 / 2 - d)) + 2 * Real.exp (-a * (1 - d)) +
        2 * Real.exp (-a * d) - 2 * Real.exp (-a * (d + 1 / 2))) / a := by
    ring
  rw [hlin, hexp_ident]
  ring

/-- Closed-form time-domain evaluation of the total integral for $a > 0$ and $0 \le d \le 1/2$:
$\int_{-\infty}^{\infty} p(a, d, t)\,dt = \frac{2}{a}\frac{\sinh(a(1 - 4d)/4)}{\cosh(a/4)}$. -/
theorem integral_windowedSquareWave_time {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    (∫ t : ℝ, windowedSquareWave a d t) =
      2 / a * (Real.sinh (a * (1 - 4 * d) / 4) / Real.cosh (a / 4)) := by
  rw [integral_windowedSquareWave_eq_period_integral ha d,
    integral_period_squareWave_shift ha hd0 hd1]
  have h1_sub :
      1 - Real.exp (-a) = 4 * Real.exp (-a / 2) * Real.sinh (a / 4) * Real.cosh (a / 4) := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have e1 : Real.exp (-a / 2) * Real.exp (a / 4) * Real.exp (a / 4) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show -a / 2 + a / 4 + a / 4 = 0 by ring, Real.exp_zero]
    have e2 : Real.exp (-a / 2) * Real.exp (-(a / 4)) * Real.exp (-(a / 4)) = Real.exp (-a) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc 1 - Real.exp (-a)
      _ = Real.exp (-a / 2) * Real.exp (a / 4) * Real.exp (a / 4) -
            Real.exp (-a / 2) * Real.exp (-(a / 4)) * Real.exp (-(a / 4)) := by rw [e1, e2]
      _ = 4 * Real.exp (-a / 2) * ((Real.exp (a / 4) - Real.exp (-(a / 4))) / 2) *
            ((Real.exp (a / 4) + Real.exp (-(a / 4))) / 2) := by ring
  have hsinh_ne : Real.sinh (a / 4) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hcosh_ne : Real.cosh (a / 4) ≠ 0 := (Real.cosh_pos _).ne'
  have hexp_ne : Real.exp (-a / 2) ≠ 0 := Real.exp_ne_zero _
  have harg : a / 4 - a * d = a * (1 - 4 * d) / 4 := by ring
  rw [h1_sub, harg]
  field_simp [ha.ne', hexp_ne, hsinh_ne, hcosh_ne]
  ring

end TimeDomain

section EquivalenceAndCorollaries

private lemma summable_odd_cos_div_sq_add (z d : ℝ) :
    Summable (fun n : ℕ ↦
      Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
        (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)) := by
  have hdom : Summable (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
    have hzeta : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact hzeta.comp_injective fun a b hab ↦ by
      have : a = b := by omega
      exact this
  refine hdom.of_norm_bounded fun n ↦ ?_
  have hn_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hz_nn : 0 ≤ 4 * z ^ 2 / Real.pi ^ 2 := by positivity
  have hden_pos : 0 < ((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2 := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc |Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d)| /
          (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)
    _ ≤ 1 / (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2) :=
        div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le
    _ ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2 :=
        one_div_le_one_div_of_le hn_pos (by linarith)

/-- Series form of Theorem 1: for $0 \le d \le 1/2$
and $z \in \mathbb{R}$,
$\sum_{n=0}^{\infty} \frac{8z}{\pi^2}\frac{\cos(2\pi(2n+1)d)}{(2n+1)^2 + 4z^2/\pi^2} =
\frac{\sinh(z(1 - 4d))}{\cosh z}$. -/
theorem hasSum_main_cosine_identity {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (z : ℝ) :
    HasSum
      (fun n : ℕ ↦
        8 * z / Real.pi ^ 2 *
          (Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
            (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)))
      (Real.sinh (z * (1 - 4 * d)) / Real.cosh z) := by
  have hpos : ∀ w : ℝ, 0 < w →
      HasSum
        (fun n : ℕ ↦
          8 * w / Real.pi ^ 2 *
            (Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
              (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * w ^ 2 / Real.pi ^ 2)))
        (Real.sinh (w * (1 - 4 * d)) / Real.cosh w) := by
    intro w hw
    let a : ℝ := 4 * w
    have ha : 0 < a := by positivity
    have hsub_seq : Tendsto
        (fun M : ℕ ↦ (∑ n ∈ Finset.Icc (-((2 * M + 1 : ℕ) : ℤ)) ((2 * M + 1 : ℕ) : ℤ),
          if Odd n then
            (8 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * I * (n : ℂ) * (d : ℂ)) /
              ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2)
          else 0).re)
        atTop
        (nhds (∫ t : ℝ, windowedSquareWave a d t)) := by
      have hre_int : (∫ t : ℝ, (windowedSquareWave a d t : ℂ)).re =
          ∫ t : ℝ, windowedSquareWave a d t := by
        rw [integral_complex_ofReal, Complex.ofReal_re]
      rw [← hre_int]
      have hidx : Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
      exact (Complex.continuous_re.tendsto _).comp
        ((tendsto_freq_sum_integral_windowedSquareWave ha d).comp hidx)
    have hpair : ∀ M : ℕ,
        (∑ n ∈ Finset.Icc (-((2 * M + 1 : ℕ) : ℤ)) ((2 * M + 1 : ℕ) : ℤ),
          if Odd n then
            (8 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * I * (n : ℂ) * (d : ℂ)) /
              ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2)
          else 0).re =
        ∑ k ∈ Finset.range (M + 1),
          16 * Real.cos (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * d) /
            (a ^ 2 + 4 * Real.pi ^ 2 * ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
      intro M
      induction M with
      | zero =>
        have hIcc1 : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
        have hm1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
        have hm0 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
        rw [Nat.zero_add, Finset.sum_range_one, Nat.mul_zero, Nat.zero_add,
          Nat.cast_one, hIcc1, Finset.sum_insert hm1, Finset.sum_insert hm0,
          Finset.sum_singleton]
        have hodd_neg1 : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
        have hodd_1 : Odd (1 : ℤ) := ⟨0, by norm_num⟩
        have hev_0 : ¬Odd (0 : ℤ) := by decide
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hodd_neg1)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hev_0 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hodd_1))]
        simp only [Int.cast_neg, Int.cast_one, neg_sq, one_pow, Complex.zero_re, Complex.add_re]
        have hre_pos : ((8 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * I * 1 * (d : ℂ)) /
            ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * 1)).re =
            8 * Real.cos (2 * Real.pi * 1 * d) / (a ^ 2 + 4 * Real.pi ^ 2 * 1) := by
          have hden : (a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * 1 =
              ((a ^ 2 + 4 * Real.pi ^ 2 * 1 : ℝ) : ℂ) := by push_cast; ring
          have hexp : Complex.exp (-2 * (Real.pi : ℂ) * I * 1 * (d : ℂ)) =
              Complex.exp (((-(2 * Real.pi * 1 * d) : ℝ) : ℂ) * I) := by
            congr 1; push_cast; ring
          rw [hden, hexp, Complex.div_ofReal_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
            Real.cos_neg]
          simp
        have hre_neg : ((8 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * I * (-1) * (d : ℂ)) /
            ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * 1)).re =
            8 * Real.cos (2 * Real.pi * 1 * d) / (a ^ 2 + 4 * Real.pi ^ 2 * 1) := by
          have hden : (a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * 1 =
              ((a ^ 2 + 4 * Real.pi ^ 2 * 1 : ℝ) : ℂ) := by push_cast; ring
          have hexp : Complex.exp (-2 * (Real.pi : ℂ) * I * (-1) * (d : ℂ)) =
              Complex.exp (((2 * Real.pi * 1 * d : ℝ) : ℂ) * I) := by
            congr 1; push_cast; ring
          rw [hden, hexp, Complex.div_ofReal_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
          simp
        rw [show 2 * Real.pi * 1 * d = Real.pi * d * 2 by ring] at hre_pos hre_neg
        rw [hre_neg, hre_pos]
        ring
      | succ M ih =>
        let N₁ : ℤ := ((2 * M + 1 : ℕ) : ℤ)
        let N₂ : ℤ := ((2 * (M + 1) + 1 : ℕ) : ℤ)
        have hN₂ : N₂ = N₁ + 2 := by dsimp [N₁, N₂]; omega
        have hset : Finset.Icc (-N₂) N₂ =
            insert (-N₂)
              (insert (-N₂ + 1) (insert (N₂ - 1) (insert N₂ (Finset.Icc (-N₁) N₁)))) := by
          ext z
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hmem1 :
            -N₂ ∉ insert (-N₂ + 1) (insert (N₂ - 1) (insert N₂ (Finset.Icc (-N₁) N₁))) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hmem2 : -N₂ + 1 ∉ insert (N₂ - 1) (insert N₂ (Finset.Icc (-N₁) N₁)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hmem3 : N₂ - 1 ∉ insert N₂ (Finset.Icc (-N₁) N₁) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hmem4 : N₂ ∉ Finset.Icc (-N₁) N₁ := by
          simp only [Finset.mem_Icc]; omega
        have hodd_N₂ : Odd N₂ := ⟨((M + 1 : ℕ) : ℤ), by omega⟩
        have hodd_negN₂ : Odd (-N₂) := hodd_N₂.neg
        have hev1 : ¬Odd (-N₂ + 1) := by
          obtain ⟨k, hk⟩ := hodd_N₂
          rintro ⟨m, hm⟩
          omega
        have hev2 : ¬Odd (N₂ - 1) := by
          obtain ⟨k, hk⟩ := hodd_N₂
          rintro ⟨m, hm⟩
          omega
        rw [show ((2 * (M + 1) + 1 : ℕ) : ℤ) = N₂ from rfl, hset,
          Finset.sum_insert hmem1, Finset.sum_insert hmem2,
          Finset.sum_insert hmem3, Finset.sum_insert hmem4,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hodd_negN₂)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hev1 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hev2 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hodd_N₂)),
          zero_add, zero_add, Complex.add_re, Complex.add_re, ih,
          Finset.sum_range_succ (n := M + 1)]
        have hre_pos : ((8 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * I * (N₂ : ℂ) * (d : ℂ)) /
            ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (N₂ : ℂ) ^ 2)).re =
            8 * Real.cos (2 * Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * d) /
              (a ^ 2 + 4 * Real.pi ^ 2 * ((2 * (M + 1) + 1 : ℕ) : ℝ) ^ 2) := by
          have hden : (a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (N₂ : ℂ) ^ 2 =
              ((a ^ 2 + 4 * Real.pi ^ 2 * ((2 * (M + 1) + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
            dsimp [N₂]; push_cast; ring
          have hexp : Complex.exp (-2 * (Real.pi : ℂ) * I * (N₂ : ℂ) * (d : ℂ)) =
              Complex.exp
                (((-(2 * Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * d) : ℝ) : ℂ) * I) := by
            congr 1; dsimp [N₂]; push_cast; ring
          rw [hden, hexp, Complex.div_ofReal_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
            Real.cos_neg]
          simp
        have hre_neg :
            ((8 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * I * ((-N₂ : ℤ) : ℂ) * (d : ℂ)) /
              ((a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * ((-N₂ : ℤ) : ℂ) ^ 2)).re =
            8 * Real.cos (2 * Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * d) /
              (a ^ 2 + 4 * Real.pi ^ 2 * ((2 * (M + 1) + 1 : ℕ) : ℝ) ^ 2) := by
          have hden : (a : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * ((-N₂ : ℤ) : ℂ) ^ 2 =
              ((a ^ 2 + 4 * Real.pi ^ 2 * ((2 * (M + 1) + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
            dsimp [N₂]; push_cast; ring
          have hexp : Complex.exp (-2 * (Real.pi : ℂ) * I * ((-N₂ : ℤ) : ℂ) * (d : ℂ)) =
              Complex.exp
                (((2 * Real.pi * ((2 * (M + 1) + 1 : ℕ) : ℝ) * d : ℝ) : ℂ) * I) := by
            congr 1; dsimp [N₂]; push_cast; ring
          rw [hden, hexp, Complex.div_ofReal_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
          simp
        rw [hre_neg, hre_pos]
        ring
    simp_rw [hpair] at hsub_seq
    have hsum_a : HasSum
        (fun k : ℕ ↦
          16 * Real.cos (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * d) /
            (a ^ 2 + 4 * Real.pi ^ 2 * ((2 * k + 1 : ℕ) : ℝ) ^ 2))
        (∫ t : ℝ, windowedSquareWave a d t) := by
      have hsumm : Summable
          (fun k : ℕ ↦
            16 * Real.cos (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * d) /
              (a ^ 2 + 4 * Real.pi ^ 2 * ((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
        have hEq : (fun k : ℕ ↦
            16 * Real.cos (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * d) /
              (a ^ 2 + 4 * Real.pi ^ 2 * ((2 * k + 1 : ℕ) : ℝ) ^ 2)) =
            (fun k : ℕ ↦
              (4 / Real.pi ^ 2) *
                (Real.cos (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * d) /
                  (((2 * k + 1 : ℕ) : ℝ) ^ 2 + 4 * w ^ 2 / Real.pi ^ 2))) := by
          ext k
          dsimp [a]
          field_simp [Real.pi_ne_zero]
          ring
        rw [hEq]
        exact (summable_odd_cos_div_sq_add w d).mul_left _
      have hlim := hsumm.hasSum.tendsto_sum_nat
      have hshift : Tendsto
          (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 1),
            16 * Real.cos (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * d) /
              (a ^ 2 + 4 * Real.pi ^ 2 * ((2 * k + 1 : ℕ) : ℝ) ^ 2))
          atTop
          (nhds (∑' k : ℕ,
            16 * Real.cos (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * d) /
              (a ^ 2 + 4 * Real.pi ^ 2 * ((2 * k + 1 : ℕ) : ℝ) ^ 2))) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      rw [tendsto_nhds_unique hsub_seq hshift]
      exact hsumm.hasSum
    rw [integral_windowedSquareWave_time ha hd0 hd1] at hsum_a
    have hmul := hsum_a.mul_left (2 * w)
    have hval : 2 * w * (2 / a * (Real.sinh (a * (1 - 4 * d) / 4) / Real.cosh (a / 4))) =
        Real.sinh (w * (1 - 4 * d)) / Real.cosh w := by
      dsimp [a]
      have ha4 : 4 * w / 4 = w := by ring
      have ha4d : 4 * w * (1 - 4 * d) / 4 = w * (1 - 4 * d) := by ring
      rw [ha4, ha4d]
      field_simp [hw.ne']
      ring
    rw [hval] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    dsimp [a]
    field_simp [Real.pi_ne_zero]
    ring
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have h := (hpos (-z) (neg_pos.mpr hz_neg)).neg
    have hval : -(Real.sinh (-z * (1 - 4 * d)) / Real.cosh (-z)) =
        Real.sinh (z * (1 - 4 * d)) / Real.cosh z := by
      rw [show -z * (1 - 4 * d) = -(z * (1 - 4 * d)) by ring, Real.sinh_neg, Real.cosh_neg]
      ring
    rw [hval] at h
    refine h.congr_fun fun k ↦ ?_
    simp only [neg_sq]
    ring
  · simp [hasSum_zero]
  · exact hpos z hz_pos

/-- Theorem 1: for $0 \le d \le 1/2$ and
$z \in \mathbb{R}$,
$\frac{8z}{\pi^2} \sum_{n=0}^{\infty} \frac{\cos(2\pi(2n+1)d)}{(2n+1)^2 + 4z^2/\pi^2} =
\frac{\sinh(z(1 - 4d))}{\cosh z}$. -/
theorem main_cosine_identity {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (z : ℝ) :
    8 * z / Real.pi ^ 2 *
        (∑' n : ℕ,
          Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
            (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)) =
      Real.sinh (z * (1 - 4 * d)) / Real.cosh z := by
  have h := (hasSum_main_cosine_identity hd0 hd1 z).tsum_eq
  rw [tsum_mul_left] at h
  exact h

/-- Series form of Corollary 2: partial-fraction expansion of $\tanh z$ for
$z \in \mathbb{R}$ (in particular $z > 0$). -/
theorem hasSum_tanh_partial_fraction (z : ℝ) :
    HasSum
      (fun n : ℕ ↦
        8 * z / Real.pi ^ 2 *
          (1 / (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)))
      (Real.tanh z) := by
  have h := hasSum_main_cosine_identity le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) z
  rw [Real.tanh_eq_sinh_div_cosh]
  simpa using h

/-- Corollary 2: for $z > 0$ (and in fact all $z \in \mathbb{R}$),
$\tanh z = \frac{8z}{\pi^2}\sum_{n=0}^{\infty}\frac{1}{(2n+1)^2 + 4z^2/\pi^2}$. -/
theorem tanh_partial_fraction {z : ℝ} (hz : 0 < z) :
    Real.tanh z =
      8 * z / Real.pi ^ 2 *
        (∑' n : ℕ, 1 / (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)) := by
  have _ := hz
  have h := (hasSum_tanh_partial_fraction z).tsum_eq
  rw [tsum_mul_left] at h
  exact h.symm

/-- Series form of Corollary 3: for $0 \le d \le 1/2$,
$\sum_{n=0}^{\infty} \frac{\cos(2\pi(2n+1)d)}{(2n+1)^2} = \frac{\pi^2}{8}(1 - 4d)$. -/
theorem hasSum_cosine_sq_series {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    HasSum
      (fun n : ℕ ↦
        Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
          ((2 * n + 1 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 8 * (1 - 4 * d)) := by
  have hdom : Summable (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
    have hzeta : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact hzeta.comp_injective fun a b hab ↦ by
      have : a = b := by omega
      exact this
  let F : ℝ → ℕ → ℝ := fun z n ↦
    Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
      (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)
  let G : ℕ → ℝ := fun n ↦
    Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) / ((2 * n + 1 : ℕ) : ℝ) ^ 2
  have hpt : ∀ n : ℕ, Tendsto (fun z : ℝ ↦ F z n) (𝓝[>] 0) (nhds (G n)) := fun n ↦ by
    dsimp [F, G]
    have hden_ne : ((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * (0 : ℝ) ^ 2 / Real.pi ^ 2 ≠ 0 := by
      positivity
    have hcont : ContinuousAt (fun z : ℝ ↦
        Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
          (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)) 0 :=
      ContinuousAt.div continuousAt_const (by fun_prop) hden_ne
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ n : ℕ, ‖F z n‖ ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    refine Filter.Eventually.of_forall fun z n ↦ ?_
    dsimp [F]
    have hden_pos : 0 < ((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden_pos]
    calc |Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d)| /
          (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)
      _ ≤ 1 / (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le
      _ ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (le_add_of_nonneg_right (by positivity))
  have htsum_lim := tendsto_tsum_of_dominated_convergence hdom hpt hbound
  have h_id_lim : Tendsto (fun z : ℝ ↦ ∑' n : ℕ, F z n) (𝓝[>] 0)
      (nhds (Real.pi ^ 2 / 8 * (1 - 4 * d))) := by
    have hnum_deriv : HasDerivAt (fun z : ℝ ↦ Real.sinh (z * (1 - 4 * d))) (1 - 4 * d) 0 := by
      have h1 : HasDerivAt (fun z : ℝ ↦ z * (1 - 4 * d)) (1 - 4 * d) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (1 - 4 * d)
      exact ((Real.hasDerivAt_sinh _).comp 0 h1).congr_deriv (by simp)
    have hnum_lim : Tendsto (fun z : ℝ ↦ Real.sinh (z * (1 - 4 * d)) / z)
        (𝓝[>] 0) (nhds (1 - 4 * d)) := by
      have hsl := hnum_deriv.tendsto_slope_zero
      refine (hsl.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr fun z ↦ ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hcosh_lim : Tendsto Real.cosh (𝓝[>] 0) (nhds 1) := by
      have hc : Tendsto Real.cosh (𝓝 0) (nhds 1) := by
        simpa using (Real.continuous_cosh.continuousAt (x := 0)).tendsto
      exact hc.mono_left nhdsWithin_le_nhds
    have hrhs_lim : Tendsto
        (fun z : ℝ ↦ Real.pi ^ 2 / 8 * (Real.sinh (z * (1 - 4 * d)) / z / Real.cosh z))
        (𝓝[>] 0) (nhds (Real.pi ^ 2 / 8 * (1 - 4 * d))) := by
      have h1 := (hnum_lim.div hcosh_lim one_ne_zero).const_mul (Real.pi ^ 2 / 8)
      simpa using h1
    refine hrhs_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    have hmain := main_cosine_identity hd0 hd1 z
    dsimp [F]
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    calc Real.pi ^ 2 / 8 * (Real.sinh (z * (1 - 4 * d)) / z / Real.cosh z)
      _ = Real.pi ^ 2 / (8 * z) * (Real.sinh (z * (1 - 4 * d)) / Real.cosh z) := by
          field_simp [hz.ne']
      _ = Real.pi ^ 2 / (8 * z) *
            (8 * z / Real.pi ^ 2 *
              ∑' n : ℕ, Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
                (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2)) := by
          rw [hmain]
      _ = ∑' n : ℕ, Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
            (((2 * n + 1 : ℕ) : ℝ) ^ 2 + 4 * z ^ 2 / Real.pi ^ 2) := by
          field_simp [hz.ne', hpi]
          refine tsum_congr fun n ↦ ?_
          congr 1
          field_simp [hpi]
  have htsum_eq : (∑' n : ℕ, G n) = Real.pi ^ 2 / 8 * (1 - 4 * d) :=
    tendsto_nhds_unique htsum_lim h_id_lim
  rw [← htsum_eq]
  refine (hdom.of_norm_bounded fun n ↦ ?_).hasSum
  dsimp [G]
  rw [abs_div, abs_of_pos (show (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ^ 2 by positivity)]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)

/-- Corollary 3: for $0 \le d \le 1/2$,
$\sum_{n=0}^{\infty} \frac{\cos(2\pi(2n+1)d)}{(2n+1)^2} = \frac{\pi^2}{8}(1 - 4d)$. -/
theorem cosine_sq_series {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    (∑' n : ℕ,
      Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
        ((2 * n + 1 : ℕ) : ℝ) ^ 2) =
      Real.pi ^ 2 / 8 * (1 - 4 * d) :=
  (hasSum_cosine_sq_series hd0 hd1).tsum_eq

/-- Equation `\label{eq:euler1}`: Fourier expansion of the first Euler polynomial $E_1(2d)$ for
$0 \le d \le 1/2$:
$E_1(2d) = 2d - \frac{1}{2} =
-\frac{4}{\pi^2}\sum_{n=0}^{\infty}\frac{\cos(2\pi(2n+1)d)}{(2n+1)^2}$. -/
theorem euler_poly_one_fourier {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    eulerFun 1 (2 * d) =
      -(4 / Real.pi ^ 2) *
        (∑' n : ℕ,
          Real.cos (2 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * d) /
            ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [eulerFun_one, cosine_sq_series hd0 hd1]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Equation `\label{eq:lhopit4}`: $\sum_{n=0}^{\infty} \frac{1}{(2n+1)^2} = \frac{\pi^2}{8}$. -/
theorem hasSum_odd_sq_recip :
    HasSum (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
  simpa using hasSum_cosine_sq_series le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)

private lemma sum_range_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), f k =
      ∑ k ∈ Finset.range N, f (2 * k) + ∑ k ∈ Finset.range N, f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Basel sum derived from `hasSum_odd_sq_recip` by splitting partial sums into even and odd
indices: $\sum_{n=1}^{\infty} \frac{1}{n^2} = \frac{\pi^2}{6}$. -/
theorem hasSum_basel :
    HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have hodd := hasSum_odd_sq_recip
  have hsumm : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have heven :
      HasSum (fun n : ℕ ↦ 1 / ((2 * n : ℕ) : ℝ) ^ 2) ((∑' n : ℕ, 1 / (n : ℝ) ^ 2) / 4) := by
    have h1 := hsumm.hasSum.mul_left (1 / 4 : ℝ)
    rw [one_div_mul_eq_div] at h1
    refine h1.congr_fun fun n ↦ ?_
    push_cast
    ring
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim_all : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), 1 / (k : ℝ) ^ 2)
      atTop (nhds (∑' n : ℕ, 1 / (n : ℝ) ^ 2)) :=
    hsumm.hasSum.tendsto_sum_nat.comp h2N
  have hlim_split : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), 1 / (k : ℝ) ^ 2)
      atTop (nhds ((∑' n : ℕ, 1 / (n : ℝ) ^ 2) / 4 + Real.pi ^ 2 / 8)) := by
    simp_rw [sum_range_two_mul]
    exact heven.tendsto_sum_nat.add hodd.tendsto_sum_nat
  have heq : (∑' n : ℕ, 1 / (n : ℝ) ^ 2) =
      (∑' n : ℕ, 1 / (n : ℝ) ^ 2) / 4 + Real.pi ^ 2 / 8 :=
    tendsto_nhds_unique hlim_all hlim_split
  have hval : (∑' n : ℕ, 1 / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by linarith
  rw [← hval]
  exact hsumm.hasSum

/-- Value form of the Basel sum: $\sum_{n=0}^{\infty} \frac{1}{n^2} = \frac{\pi^2}{6}$. -/
theorem basel_sum :
    (∑' n : ℕ, 1 / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 :=
  hasSum_basel.tsum_eq

end EquivalenceAndCorollaries

end Papers.arxiv_2607_15304
