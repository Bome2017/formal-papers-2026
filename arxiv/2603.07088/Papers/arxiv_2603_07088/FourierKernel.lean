module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.Defs
public import Papers.arxiv_2603_07088.PerturbedPolygon
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.ZetaValues

/-!
# Fourier Expansions and Difference-Quotient Kernel Orthogonality

Formalizes the first two analytic ingredients of Appendix D (`app:comp_J`) of `arXiv:2603.07088`:

1. Fourier cosine expansion of `tri` (`lem:triFourier`) and complex exponential Fourier expansion
   of `gPerturb x * exp (x * I)` with explicit coefficients `fPerturbCoeff`.
2. Integral of products of difference-quotient kernels `rkKernel` (`lem:RkIntegral`).

## Main declarations

- `Papers.arxiv_2603_07088.hasSum_tri_fourier`, `summable_tri_fourier_bound`,
  `tendstoUniformly_tri_fourier`: Fourier cosine expansion and uniform convergence for `tri`
- `Papers.arxiv_2603_07088.fPerturbCoeff`, `summable_fPerturbCoeff`,
  `summable_one_add_abs_fPerturbCoeff_mul`, `hasSum_gPerturb_mul_exp`:
  Fourier coefficients and complex exponential expansion of `gPerturb x * exp (x * I)`
- `Papers.arxiv_2603_07088.rkKernel`, `rkPoly`, `integral_rkKernel_mul_rkKernel`:
  difference-quotient kernels and orthogonality integral (`lem:RkIntegral`), with shared
  exponential helpers `continuous_exp_int_mul_I`, `norm_exp_int_mul_I`,
  `integral_exp_int_mul_I`

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Appendix D (`lem:triFourier`, `lem:RkIntegral`, `lem:Jvalue` coefficient expansion)

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

theorem continuous_exp_int_mul_I (m : ℤ) :
    Continuous (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) :=
  Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

theorem intervalIntegrable_exp_int_mul_I (m : ℤ) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I))
      MeasureTheory.volume 0 (2 * Real.pi) :=
  (continuous_exp_int_mul_I m).intervalIntegrable _ _

theorem norm_exp_int_mul_I (m : ℤ) (t : ℝ) :
    ‖Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
  rw [show (m : ℂ) * (t : ℂ) * Complex.I = (((m : ℝ) * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-! ### 1. Fourier Expansion of `tri` and `gPerturb` (`lem:triFourier`) -/

private theorem hasSum_tri_fourier_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc 0 Real.pi) :
    HasSum
      (fun m : ℕ ↦
        (8 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) *
          Real.cos (((2 * m + 1 : ℕ) : ℝ) * y))
      (tri y) := by
  set t : ℝ := y / (2 * Real.pi)
  have ht0 : 0 ≤ t := div_nonneg hy.1 Real.two_pi_pos.le
  have ht_half : t ≤ 1 / 2 := by rw [div_le_iff₀ Real.two_pi_pos]; linarith [hy.2]
  have hfull := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero
    ⟨ht0, ht_half.trans (by norm_num)⟩
  have hdouble := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := 2 * t)
    ⟨by linarith, by linarith⟩
  have hbern_eval : ∀ x : ℝ,
      ((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / (((2 * 1).factorial : ℕ) : ℝ) *
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x) =
      Real.pi ^ 2 * (x ^ 2 - x + 1 / 6) := fun x ↦ by
    have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x =
        x ^ 2 - x + 1 / 6 := by
      simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_zero, bernoulli_one,
        bernoulli_two]
      ring
    rw [hb, mul_one, Nat.factorial_two]; push_cast; ring
  rw [hbern_eval t] at hfull
  rw [hbern_eval (2 * t)] at hdouble
  let a : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * (n : ℝ) * t)
  have hfull_a : HasSum a (Real.pi ^ 2 * (t ^ 2 - t + 1 / 6)) := by
    simpa [a, mul_one] using hfull
  have heven_a : HasSum (fun m : ℕ ↦ a (2 * m))
      (1 / 4 * (Real.pi ^ 2 * ((2 * t) ^ 2 - 2 * t + 1 / 6))) := by
    refine (hdouble.mul_left (1 / 4 : ℝ)).congr_fun fun m ↦ ?_
    dsimp [a]; push_cast
    rw [show 2 * Real.pi * (2 * (m : ℝ)) * t = 2 * Real.pi * (m : ℝ) * (2 * t) by ring]
    ring
  have hs_odd : Summable (fun m : ℕ ↦ a (2 * m + 1)) := by
    refine Summable.of_norm_bounded
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective)
      fun m ↦ ?_
    dsimp [a]
    rw [abs_mul, abs_div, abs_one]
    have hpow : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ 2 * m + 1)) 2
    have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [abs_of_pos hpos]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (one_div_le_one_div_of_le (by positivity) hpow)
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), a k =
      (∑ m ∈ Finset.range N, a (2 * m)) + ∑ m ∈ Finset.range N, a (2 * m + 1) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim_eq : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), a k) atTop
      (𝓝 (1 / 4 * (Real.pi ^ 2 * ((2 * t) ^ 2 - 2 * t + 1 / 6)) +
        ∑' m : ℕ, a (2 * m + 1))) :=
    (heven_a.tendsto_sum_nat.add hs_odd.hasSum.tendsto_sum_nat).congr fun N ↦ (hpart N).symm
  have htsum_eq : ∑' m : ℕ, a (2 * m + 1) = Real.pi ^ 2 / 8 * (1 - 4 * t) := by
    have hu := tendsto_nhds_unique (hfull_a.tendsto_sum_nat.comp h2N) hlim_eq
    linarith
  have hres := (htsum_eq ▸ hs_odd.hasSum).mul_left (8 / Real.pi ^ 2)
  have htri_y : 8 / Real.pi ^ 2 * (Real.pi ^ 2 / 8 * (1 - 4 * t)) = tri y := by
    rw [tri_eq_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩, abs_of_nonneg hy.1]
    dsimp [t]; field_simp [Real.pi_ne_zero]; ring
  rw [htri_y] at hres
  refine hres.congr_fun fun m ↦ ?_
  dsimp [a, t]
  rw [show 2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) * (y / (2 * Real.pi)) =
      ((2 * m + 1 : ℕ) : ℝ) * y by field_simp [Real.pi_ne_zero]]
  ring

/-- Lemma (`lem:triFourier`): the triangular wave admits the Fourier cosine expansion
$\mathrm{tri}(x) = \sum_{m=0}^\infty \frac{8}{\pi^2 (2m+1)^2} \cos((2m+1)x)$. -/
theorem hasSum_tri_fourier (x : ℝ) :
    HasSum
      (fun m : ℕ ↦
        (8 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) *
          Real.cos (((2 * m + 1 : ℕ) : ℝ) * x))
      (tri x) := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos x (-Real.pi)
  rw [Set.mem_Ioc, zsmul_eq_mul] at hk
  set u : ℝ := x + k * (2 * Real.pi)
  set y : ℝ := |u|
  have hy : y ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg u, abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩
  have htri_eq : tri y = tri x := by
    have h1 : tri u = tri x := tri_add_int_mul_two_pi x k
    rcases le_total 0 u with hu | hu
    · simp only [y, abs_of_nonneg hu]; exact h1
    · simp only [y, abs_of_nonpos hu, tri_neg]; exact h1
  have hcos_eq : ∀ m : ℕ,
      Real.cos (((2 * m + 1 : ℕ) : ℝ) * y) = Real.cos (((2 * m + 1 : ℕ) : ℝ) * x) := fun m ↦ by
    have hper : Real.cos (((2 * m + 1 : ℕ) : ℝ) * u) =
        Real.cos (((2 * m + 1 : ℕ) : ℝ) * x) := by
      rw [show ((2 * m + 1 : ℕ) : ℝ) * u =
          ((2 * m + 1 : ℕ) : ℝ) * x + (((2 * m + 1 : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) by
          dsimp [u]; push_cast; ring,
        Real.cos_add_int_mul_two_pi]
    rcases le_total 0 u with hu | hu
    · simp only [y, abs_of_nonneg hu]; exact hper
    · simp only [y, abs_of_nonpos hu, mul_neg, Real.cos_neg]; exact hper
  simpa only [htri_eq, hcos_eq] using hasSum_tri_fourier_of_mem_Icc hy

/-- Absolute convergence of the Fourier cosine series of `tri`. -/
theorem summable_tri_fourier_bound :
    Summable (fun m : ℕ ↦ 8 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) := by
  have hbound := (Harmonic.summable_one_div_two_mul_add_one_pow (n := 2) (by norm_num)).mul_left
    (8 / Real.pi ^ 2)
  refine hbound.congr fun m ↦ ?_
  push_cast; field_simp [Real.pi_ne_zero]

/-- Uniform convergence of the Fourier cosine partial sums of `tri` (`lem:triFourier`). -/
theorem tendstoUniformly_tri_fourier :
    TendstoUniformly
      (fun N : ℕ ↦ fun x : ℝ ↦
        ∑ m ∈ Finset.range N,
          (8 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) *
            Real.cos (((2 * m + 1 : ℕ) : ℝ) * x))
      tri atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let M : ℕ → ℝ := fun m ↦ 8 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)
  have hM_sum : Summable M := summable_tri_fourier_bound
  have ht_tail : Tendsto (fun N : ℕ ↦ (∑' m : ℕ, M m) - ∑ m ∈ Finset.range N, M m)
      atTop (𝓝 0) := by
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' m : ℕ, M m)).sub hM_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at ht_tail
  obtain ⟨N₀, hN₀⟩ := ht_tail ε hε
  filter_upwards [eventually_ge_atTop N₀] with N hN x
  have hsum_x := hasSum_tri_fourier x
  have hinj : Function.Injective (fun m : ℕ ↦ m + N) := fun _ _ h ↦ by dsimp at h; omega
  have hM_shift : Summable (fun m : ℕ ↦ M (m + N)) := hM_sum.comp_injective hinj
  have hterm_sum :
      Summable (fun m : ℕ ↦ M (m + N) * Real.cos (((2 * (m + N) + 1 : ℕ) : ℝ) * x)) :=
    hM_shift.of_norm_bounded fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp [M]; positivity)]
      exact mul_le_of_le_one_right (by dsimp [M]; positivity) (Real.abs_cos_le_one _)
  have hdiff : tri x - ∑ m ∈ Finset.range N, M m * Real.cos (((2 * m + 1 : ℕ) : ℝ) * x) =
      ∑' m : ℕ, M (m + N) * Real.cos (((2 * (m + N) + 1 : ℕ) : ℝ) * x) := by
    rw [← hsum_x.tsum_eq]
    have hsplit := hsum_x.summable.sum_add_tsum_nat_add N
    linarith
  have hnorm_tail :
      ‖∑' m : ℕ, M (m + N) * Real.cos (((2 * (m + N) + 1 : ℕ) : ℝ) * x)‖ ≤
        ∑' m : ℕ, M (m + N) := by
    refine (norm_tsum_le_tsum_norm hterm_sum.norm).trans ?_
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hterm_sum.norm hM_shift
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp [M]; positivity)]
    exact mul_le_of_le_one_right (by dsimp [M]; positivity) (Real.abs_cos_le_one _)
  have htail_eq : ∑' m : ℕ, M (m + N) = (∑' m : ℕ, M m) - ∑ m ∈ Finset.range N, M m := by
    have hsplit := hM_sum.sum_add_tsum_nat_add N; linarith
  have hlt : ∑' m : ℕ, M (m + N) < ε := by
    have h1 := hN₀ N hN
    have hnn : 0 ≤ (∑' m : ℕ, M m) - ∑ m ∈ Finset.range N, M m := by
      rw [← htail_eq]; exact tsum_nonneg fun _ ↦ by dsimp [M]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    rwa [htail_eq]
  rw [Real.dist_eq, hdiff]
  exact hnorm_tail.trans_lt hlt

/-- Fourier coefficients $a_k$ of $f(\theta) = g(\theta) e^{i\theta}$ (`lem:Jvalue`):
$a_{1 \pm 3r} = \frac{4}{\pi^2 r^2}$ for odd $r \ge 1$ and $0$ otherwise. -/
noncomputable def fPerturbCoeff (k : ℤ) : ℝ :=
  if 3 ∣ (k - 1).natAbs ∧ Odd ((k - 1).natAbs / 3) then
    4 / (Real.pi ^ 2 * (((k - 1).natAbs / 3 : ℕ) : ℝ) ^ 2)
  else 0

theorem fPerturbCoeff_def (k : ℤ) :
    fPerturbCoeff k =
      if 3 ∣ (k - 1).natAbs ∧ Odd ((k - 1).natAbs / 3) then
        4 / (Real.pi ^ 2 * (((k - 1).natAbs / 3 : ℕ) : ℝ) ^ 2)
      else 0 := by rfl

theorem fPerturbCoeff_nonneg (k : ℤ) : 0 ≤ fPerturbCoeff k := by
  rw [fPerturbCoeff_def]; split_ifs <;> positivity

theorem fPerturbCoeff_two_sub (k : ℤ) : fPerturbCoeff (2 - k) = fPerturbCoeff k := by
  rw [fPerturbCoeff_def, fPerturbCoeff_def,
    show (2 - k - 1 : ℤ).natAbs = (k - 1).natAbs by
      rw [show (2 - k - 1 : ℤ) = -(k - 1) by ring, Int.natAbs_neg]]

theorem fPerturbCoeff_add_three_mul (m : ℕ) :
    fPerturbCoeff (1 + 3 * (2 * m + 1 : ℤ)) =
      4 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
  have h1 : (1 + 3 * (2 * m + 1 : ℤ) - 1).natAbs = 3 * (2 * m + 1) := by
    rw [show 1 + 3 * (2 * m + 1 : ℤ) - 1 = ((3 * (2 * m + 1) : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]
  have h2 : (3 * (2 * m + 1)) / 3 = 2 * m + 1 := Nat.mul_div_right _ (by norm_num)
  rw [fPerturbCoeff_def,
    ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by rw [h1]; exact dvd_mul_right 3 _,
      by rw [h1, h2]; exact ⟨m, by ring⟩⟩ hn),
    h1, h2]

theorem fPerturbCoeff_sub_three_mul (m : ℕ) :
    fPerturbCoeff (1 - 3 * (2 * m + 1 : ℤ)) =
      4 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [show (1 - 3 * (2 * m + 1 : ℤ)) = 2 - (1 + 3 * (2 * m + 1 : ℤ)) by ring,
    fPerturbCoeff_two_sub, fPerturbCoeff_add_three_mul]

/-- Indexing bijection from `ℕ ⊕ ℕ` onto `{1 ± 3(2m + 1) : m ∈ ℕ}`. -/
noncomputable def oddThreeSplit (s : ℕ ⊕ ℕ) : ℤ :=
  match s with
  | Sum.inl m => 1 + 3 * (2 * m + 1 : ℤ)
  | Sum.inr m => 1 - 3 * (2 * m + 1 : ℤ)

theorem oddThreeSplit_def (s : ℕ ⊕ ℕ) :
    oddThreeSplit s =
      match s with
      | Sum.inl m => 1 + 3 * (2 * m + 1 : ℤ)
      | Sum.inr m => 1 - 3 * (2 * m + 1 : ℤ) := by rfl

@[simp] theorem oddThreeSplit_inl (m : ℕ) :
    oddThreeSplit (Sum.inl m) = 1 + 3 * (2 * m + 1 : ℤ) := by rfl

@[simp] theorem oddThreeSplit_inr (m : ℕ) :
    oddThreeSplit (Sum.inr m) = 1 - 3 * (2 * m + 1 : ℤ) := by rfl

theorem oddThreeSplit_injective : Function.Injective oddThreeSplit := by
  rintro (m₁ | m₁) (m₂ | m₂) h <;> dsimp [oddThreeSplit] at h
  · congr 1; omega
  · omega
  · omega
  · congr 1; omega

private theorem mem_range_oddThreeSplit_iff (k : ℤ) :
    k ∈ Set.range oddThreeSplit ↔ 3 ∣ (k - 1).natAbs ∧ Odd ((k - 1).natAbs / 3) := by
  constructor
  · rintro ⟨m | m, rfl⟩ <;> dsimp [oddThreeSplit]
    · have h1 : (1 + 3 * (2 * m + 1 : ℤ) - 1).natAbs = 3 * (2 * m + 1) := by
        rw [show 1 + 3 * (2 * m + 1 : ℤ) - 1 = ((3 * (2 * m + 1) : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_natCast]
      rw [h1, Nat.mul_div_right _ (by norm_num)]
      exact ⟨dvd_mul_right 3 _, ⟨m, by ring⟩⟩
    · have h1 : (1 - 3 * (2 * m + 1 : ℤ) - 1).natAbs = 3 * (2 * m + 1) := by
        rw [show 1 - 3 * (2 * m + 1 : ℤ) - 1 = -((3 * (2 * m + 1) : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_neg, Int.natAbs_natCast]
      rw [h1, Nat.mul_div_right _ (by norm_num)]
      exact ⟨dvd_mul_right 3 _, ⟨m, by ring⟩⟩
  · rintro ⟨hdvd, ⟨m, hm⟩⟩
    have hnat : (k - 1).natAbs = 3 * (2 * m + 1) := by
      have := Nat.mul_div_cancel' hdvd; omega
    rcases Int.natAbs_eq (k - 1) with hpos | hneg
    · exact ⟨Sum.inl m, by dsimp [oddThreeSplit]; omega⟩
    · exact ⟨Sum.inr m, by dsimp [oddThreeSplit]; omega⟩

theorem fPerturbCoeff_eq_zero_of_not_mem {k : ℤ}
    (hk : k ∉ Set.range oddThreeSplit) : fPerturbCoeff k = 0 := by
  rw [mem_range_oddThreeSplit_iff] at hk
  rw [fPerturbCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- Summability of `fPerturbCoeff` over `ℤ`. -/
theorem summable_fPerturbCoeff : Summable fPerturbCoeff := by
  rw [← oddThreeSplit_injective.summable_iff (fun k hk ↦ fPerturbCoeff_eq_zero_of_not_mem hk)]
  have hs : Summable (fun m : ℕ ↦ 4 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_tri_fourier_bound.mul_left (1 / 2 : ℝ)).congr fun m ↦ by ring
  exact Summable.sum _ (hs.congr fun m ↦ (fPerturbCoeff_add_three_mul m).symm)
    (hs.congr fun m ↦ (fPerturbCoeff_sub_three_mul m).symm)

/-- Summability of the weighted quadratic Fourier coefficients `(1 + |k - 1|) |a_k a_{2-k}|`. -/
theorem summable_one_add_abs_fPerturbCoeff_mul :
    Summable (fun k : ℤ ↦
      (1 + |(k : ℝ) - 1|) * ‖(fPerturbCoeff k : ℂ) * (fPerturbCoeff (2 - k) : ℂ)‖) := by
  have hzero : ∀ k : ℤ, k ∉ Set.range oddThreeSplit →
      (1 + |(k : ℝ) - 1|) * ‖(fPerturbCoeff k : ℂ) * (fPerturbCoeff (2 - k) : ℂ)‖ = 0 :=
    fun k hk ↦ by simp [fPerturbCoeff_eq_zero_of_not_mem hk]
  rw [← oddThreeSplit_injective.summable_iff hzero]
  have hcub : Summable (fun m : ℕ ↦
      (1 + 3 * ((2 * m + 1 : ℕ) : ℝ)) *
        (4 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) ^ 2) := by
    have hbound := (Harmonic.summable_one_div_two_mul_add_one_pow (n := 3) (by norm_num)).mul_left
      (64 / Real.pi ^ 4)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hbound
    set r : ℝ := 2 * (m : ℝ) + 1
    have hr1 : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show ((2 * m + 1 : ℕ) : ℝ) = r by dsimp [r]; push_cast; ring]
    calc (1 + 3 * r) * (4 / (Real.pi ^ 2 * r ^ 2)) ^ 2
        ≤ (4 * r) * (4 / (Real.pi ^ 2 * r ^ 2)) ^ 2 := by gcongr; linarith
      _ = 64 / Real.pi ^ 4 * (1 / r ^ 3) := by field_simp [Real.pi_ne_zero]; ring
  have hmatch : ∀ k : ℤ,
      (1 + |(k : ℝ) - 1|) * ‖(fPerturbCoeff k : ℂ) * (fPerturbCoeff (2 - k) : ℂ)‖ =
      (1 + |(k : ℝ) - 1|) * (fPerturbCoeff k) ^ 2 := fun k ↦ by
    rw [fPerturbCoeff_two_sub, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (fPerturbCoeff_nonneg k) (fPerturbCoeff_nonneg k)), sq]
  refine Summable.sum _ (hcub.congr fun m ↦ ?_) (hcub.congr fun m ↦ ?_)
  · dsimp [oddThreeSplit]; rw [hmatch, fPerturbCoeff_add_three_mul]
    rw [show |((1 + 3 * (2 * m + 1 : ℤ) : ℤ) : ℝ) - 1| = 3 * ((2 * m + 1 : ℕ) : ℝ) by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]]
  · dsimp [oddThreeSplit]; rw [hmatch, fPerturbCoeff_sub_three_mul]
    rw [show |((1 - 3 * (2 * m + 1 : ℤ) : ℤ) : ℝ) - 1| = 3 * ((2 * m + 1 : ℕ) : ℝ) by
      push_cast; rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]]

/-- Complex exponential Fourier expansion of $g(\theta) e^{i\theta}$ (`lem:triFourier`,
`lem:Jvalue`): $(g(x) : \mathbb{C}) e^{ix} = \sum_{k \in \mathbb{Z}} a_k e^{ikx}$. -/
theorem hasSum_gPerturb_mul_exp (x : ℝ) :
    HasSum
      (fun k : ℤ ↦
        (fPerturbCoeff k : ℂ) * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I))
      ((gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) := by
  let F : ℤ → ℂ := fun k ↦
    (fPerturbCoeff k : ℂ) * Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)
  have hF_summable : Summable F :=
    Summable.of_norm_bounded summable_fPerturbCoeff fun k ↦ by
      dsimp [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fPerturbCoeff_nonneg k), norm_exp_int_mul_I, mul_one]
  have htri_c :=
    ((Complex.ofRealCLM.hasSum (hasSum_tri_fourier (3 * x))).mul_right
      (Complex.exp ((x : ℂ) * Complex.I)))
  have hterm : ∀ m : ℕ,
      (((8 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (((2 * m + 1 : ℕ) : ℝ) * (3 * x)) : ℝ) : ℂ) *
        Complex.exp ((x : ℂ) * Complex.I)) =
      F (oddThreeSplit (Sum.inl m)) + F (oddThreeSplit (Sum.inr m)) := fun m ↦ by
    dsimp [F, oddThreeSplit]
    rw [fPerturbCoeff_add_three_mul, fPerturbCoeff_sub_three_mul, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.cos,
      show ((1 + 3 * (2 * m + 1 : ℤ) : ℤ) : ℂ) * (x : ℂ) * Complex.I =
        (((2 * m + 1 : ℕ) : ℂ) * (3 * (x : ℂ))) * Complex.I + (x : ℂ) * Complex.I by
        push_cast; ring,
      show ((1 - 3 * (2 * m + 1 : ℤ) : ℤ) : ℂ) * (x : ℂ) * Complex.I =
        -(((2 * m + 1 : ℕ) : ℂ) * (3 * (x : ℂ))) * Complex.I + (x : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_add, Complex.exp_add]
    push_cast; ring
  have hsum_nat : HasSum (fun m : ℕ ↦ F (oddThreeSplit (Sum.inl m)) +
      F (oddThreeSplit (Sum.inr m))) ((gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) := by
    rw [gPerturb_def]
    exact htri_c.congr_fun fun m ↦ (hterm m).symm
  have hF_split : Summable (F ∘ oddThreeSplit) :=
    hF_summable.comp_injective oddThreeSplit_injective
  have hF_inl : Summable (fun m : ℕ ↦ F (oddThreeSplit (Sum.inl m))) :=
    hF_split.comp_injective Sum.inl_injective
  have hF_inr : Summable (fun m : ℕ ↦ F (oddThreeSplit (Sum.inr m))) :=
    hF_split.comp_injective Sum.inr_injective
  have htsum_eq : ∑' k : ℤ, F k = (gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
    have h1 : ∑' k : ℤ, F k = ∑' s : ℕ ⊕ ℕ, F (oddThreeSplit s) :=
      (oddThreeSplit_injective.tsum_eq fun k hk ↦ by
        by_contra hmem; exact hk (by simp [F, fPerturbCoeff_eq_zero_of_not_mem hmem])).symm
    rw [h1, Summable.tsum_sum hF_inl hF_inr, ← hF_inl.tsum_add hF_inr, hsum_nat.tsum_eq]
  rw [← htsum_eq]
  exact hF_summable.hasSum

/-! ### 2. Kernel Difference Quotient `rkKernel` (`lem:RkIntegral`) -/

/-- The trigonometric difference quotient $R_k(x, y) = \frac{e^{ikx} - e^{iky}}{e^{ix} - e^{iy}}$
(set to `0` when $e^{ix} = e^{iy}$). -/
noncomputable def rkKernel (k : ℤ) (x y : ℝ) : ℂ :=
  if Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) then 0
  else (Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) -
      Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I)) /
    (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I))

theorem rkKernel_def (k : ℤ) (x y : ℝ) :
    rkKernel k x y =
      if Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) then 0
      else (Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) -
          Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I)) /
        (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)) := by rfl

private noncomputable def rkCoeffSet (k : ℤ) : Finset ℤ :=
  if 0 ≤ k then Finset.Ico 0 k else Finset.Ico k 0

private noncomputable def rkSign (k : ℤ) : ℂ :=
  if 0 ≤ k then 1 else -1

/-- Trigonometric polynomial expansion agreeing a.e. with `rkKernel k x y`. -/
noncomputable def rkPoly (k : ℤ) (x y : ℝ) : ℂ :=
  rkSign k * ∑ a ∈ rkCoeffSet k,
    Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I) *
      Complex.exp (((k - 1 - a : ℤ) : ℂ) * (y : ℂ) * Complex.I)

theorem rkPoly_def (k : ℤ) (x y : ℝ) :
    rkPoly k x y =
      (if 0 ≤ k then (1 : ℂ) else -1) *
        ∑ a ∈ (if 0 ≤ k then Finset.Ico 0 k else Finset.Ico k 0),
          Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I) *
            Complex.exp (((k - 1 - a : ℤ) : ℂ) * (y : ℂ) * Complex.I) := by rfl

private theorem rkKernel_eq_rkPoly_of_ne {k : ℤ} {x y : ℝ}
    (hne : Complex.exp ((x : ℂ) * Complex.I) ≠ Complex.exp ((y : ℂ) * Complex.I)) :
    rkKernel k x y = rkPoly k x y := by
  rw [rkKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  set z : ℂ := Complex.exp ((x : ℂ) * Complex.I)
  set w : ℂ := Complex.exp ((y : ℂ) * Complex.I)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hpow_z : ∀ a : ℤ, Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I) = z ^ a := fun a ↦ by
    dsimp [z]; rw [← Complex.exp_int_mul]; congr 1; ring
  have hpow_w : ∀ a : ℤ, Complex.exp ((a : ℂ) * (y : ℂ) * Complex.I) = w ^ a := fun a ↦ by
    dsimp [w]; rw [← Complex.exp_int_mul]; congr 1; ring
  rw [hpow_z k, hpow_w k]
  have hrk : rkPoly k x y = rkSign k * ∑ a ∈ rkCoeffSet k, z ^ a * w ^ (k - 1 - a) := by
    dsimp [rkPoly]
    refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [hpow_z a, hpow_w (k - 1 - a)]
  rw [hrk]
  by_cases hk0 : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    simp only [rkSign, rkCoeffSet, Int.natCast_nonneg, ite_true, zpow_natCast]
    rcases n with _ | n
    · simp
    · have hreindex : ∑ a ∈ Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ),
          z ^ a * w ^ (((n + 1 : ℕ) : ℤ) - 1 - a) =
          ∑ i ∈ Finset.range (n + 1), z ^ i * w ^ (n - i) := by
        refine Finset.sum_bij (fun a _ ↦ a.toNat) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
          (fun i hi ↦ ?_) (fun a ha ↦ ?_)
        · rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
        · rw [Finset.mem_Ico] at ha₁ ha₂; omega
        · rw [Finset.mem_range] at hi
          exact ⟨(i : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Int.toNat_natCast i⟩
        · rw [Finset.mem_Ico] at ha
          obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le ha.1
          rw [Int.toNat_natCast, zpow_natCast,
            show (((n + 1 : ℕ) : ℤ) - 1 - (i : ℤ)) = ((n - i : ℕ) : ℤ) by omega, zpow_natCast]
      rw [one_mul, hreindex, div_eq_iff (sub_ne_zero.mpr hne), mul_comm _ (z - w)]
      exact ((Commute.all z w).mul_geom_sum₂ (n + 1)).symm
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, k = -((p + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    subst hp
    simp only [rkSign, rkCoeffSet, hk0, ite_false]
    set u : ℂ := z⁻¹
    set v : ℂ := w⁻¹
    have huv0 : u - v ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (inv_inj.mp h))
    have hpos_geom : u ^ (p + 1) - v ^ (p + 1) =
        (u - v) * ∑ i ∈ Finset.range (p + 1), u ^ i * v ^ (p - i) :=
      ((Commute.all u v).mul_geom_sum₂ (p + 1)).symm
    have hdiff : z - w = -(z * w * (u - v)) := by dsimp [u, v]; field_simp [hz0, hw0]; ring
    have hnum : z ^ (-((p + 1 : ℕ) : ℤ)) - w ^ (-((p + 1 : ℕ) : ℤ)) =
        u ^ (p + 1) - v ^ (p + 1) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, inv_pow]
    have hquot : ((u - v) * ∑ i ∈ Finset.range (p + 1), u ^ i * v ^ (p - i)) /
          -(z * w * (u - v)) =
        -(∑ i ∈ Finset.range (p + 1), u ^ (i + 1) * v ^ (p + 1 - i)) := by
      rw [div_neg]
      congr 1
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero hz0 hw0) huv0)]
      calc (u - v) * ∑ i ∈ Finset.range (p + 1), u ^ i * v ^ (p - i)
          = (u - v) * ∑ i ∈ Finset.range (p + 1),
              (z * u) * (w * v) * (u ^ i * v ^ (p - i)) := by
            simp [u, v, mul_inv_cancel₀ hz0, mul_inv_cancel₀ hw0]
        _ = (∑ i ∈ Finset.range (p + 1), u ^ (i + 1) * v ^ (p + 1 - i)) *
              (z * w * (u - v)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            rw [show p + 1 - i = (p - i) + 1 by omega, pow_succ, pow_succ]; ring
    rw [hnum, hpos_geom, hdiff, hquot, neg_one_mul]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ -((i + 1 : ℕ) : ℤ))
      (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega)
      (fun i₁ _ i₂ _ h ↦ by omega)
      (fun a ha ↦ by
        rw [Finset.mem_Ico] at ha
        exact ⟨(-a - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [zpow_neg, zpow_natCast, ← inv_pow,
          show -((p + 1 : ℕ) : ℤ) - 1 - -((i + 1 : ℕ) : ℤ) = -((p + 1 - i : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast, ← inv_pow])

theorem integral_exp_int_mul_I (m : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hm0 : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ (1 / ((m : ℂ) * Complex.I)) *
          Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I))
          (Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I)) x := fun x _ ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I))
          (Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) * ((m : ℂ) * Complex.I)) x :=
        (Complex.hasDerivAt_exp _).comp x (by simpa using
          ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (m : ℂ)).mul_const Complex.I)
      convert hexp.const_mul (1 / ((m : ℂ) * Complex.I)) using 1
      field_simp [hm0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_exp_int_mul_I m),
      show (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, sub_self]

private theorem rkKernel_ae_eq_rkPoly (k : ℤ) (y : ℝ) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      rkKernel k x y = rkPoly k x y := by
  have hsub : {x : ℝ | Complex.exp ((x : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I)} =
      Set.range (fun n : ℤ ↦ y + n * (2 * Real.pi)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 : ((x - y - (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          ((0 : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination hn
      have h2 := Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero h1)
      linarith
    · rintro ⟨n, rfl⟩
      exact ⟨n, by push_cast; ring⟩
  have hct : Set.Countable {x : ℝ | Complex.exp ((x : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I)} := hsub ▸ Set.countable_range _
  have hae : ∀ᵐ (x : ℝ) ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      Complex.exp ((x : ℂ) * Complex.I) ≠ Complex.exp ((y : ℂ) * Complex.I) :=
    Set.Countable.ae_notMem hct (MeasureTheory.volume : MeasureTheory.Measure ℝ)
  filter_upwards [MeasureTheory.ae_restrict_of_ae hae] with x hx
  exact rkKernel_eq_rkPoly_of_ne hx

theorem continuous_rkPoly (k : ℤ) : Continuous (fun p : ℝ × ℝ ↦ rkPoly k p.1 p.2) := by
  dsimp [rkPoly]
  refine continuous_const.mul (continuous_finsetSum _ fun a _ ↦ ?_)
  exact ((continuous_exp_int_mul_I a).comp continuous_fst).mul
    ((continuous_exp_int_mul_I (k - 1 - a)).comp continuous_snd)

theorem intervalIntegrable_rkKernel_mul (k l : ℤ) (y : ℝ) :
    IntervalIntegrable (fun x ↦ rkKernel k x y * rkKernel l x y)
      MeasureTheory.volume 0 (2 * Real.pi) := by
  have hint_poly : IntervalIntegrable (fun x ↦ rkPoly k x y * rkPoly l x y)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (((continuous_rkPoly k).mul (continuous_rkPoly l)).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  refine hint_poly.congr_ae ?_
  rw [Set.uIoc_of_le Real.two_pi_pos.le]
  filter_upwards [rkKernel_ae_eq_rkPoly k y, rkKernel_ae_eq_rkPoly l y] with x hx1 hx2
  rw [hx1, hx2]

theorem integral_rkKernel_mul_eq_rkPoly (k l : ℤ) (y : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), rkKernel k x y * rkKernel l x y) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), rkPoly k x y * rkPoly l x y := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [rkKernel_ae_eq_rkPoly k y, rkKernel_ae_eq_rkPoly l y] with x hx1 hx2
  rw [hx1, hx2]

theorem intervalIntegrable_outer_rkPoly (k l : ℤ) :
    IntervalIntegrable
      (fun y : ℝ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), rkPoly k x y * rkPoly l x y)
      MeasureTheory.volume 0 (2 * Real.pi) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y x ↦ rkPoly k x y * rkPoly l x y)
    (((continuous_rkPoly k).mul (continuous_rkPoly l)).comp continuous_swap)
    0 (2 * Real.pi)).intervalIntegrable _ _

/-- Lemma (`lem:RkIntegral`): for all integers $k, \ell$,
$\frac{1}{4\pi^2} \int_0^{2\pi} \int_0^{2\pi} R_k(x, y) R_\ell(x, y)\,dx\,dy$ equals
$1 - |k - 1|$ if $k + \ell = 2$, and $0$ otherwise. -/
theorem integral_rkKernel_mul_rkKernel (k l : ℤ) :
    (1 / (4 * Real.pi ^ 2 : ℂ)) *
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        ∫ x in (0 : ℝ)..(2 * Real.pi), rkKernel k x y * rkKernel l x y =
      if k + l = 2 then (1 - |((k : ℝ) - 1)| : ℂ) else 0 := by
  simp_rw [integral_rkKernel_mul_eq_rkPoly]
  have hexpand : ∀ x y : ℝ, rkPoly k x y * rkPoly l x y =
      (rkSign k * rkSign l) * ∑ a₁ ∈ rkCoeffSet k, ∑ a₂ ∈ rkCoeffSet l,
        Complex.exp (((a₁ + a₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I) *
          Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I) := by
    intro x y; dsimp [rkPoly]
    rw [mul_mul_mul_comm, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    have hx : Complex.exp ((a₁ : ℂ) * (x : ℂ) * Complex.I) *
          Complex.exp ((a₂ : ℂ) * (x : ℂ) * Complex.I) =
        Complex.exp (((a₁ + a₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hy : Complex.exp (((k - 1 - a₁ : ℤ) : ℂ) * (y : ℂ) * Complex.I) *
          Complex.exp (((l - 1 - a₂ : ℤ) : ℂ) * (y : ℂ) * Complex.I) =
        Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (Complex.exp ((a₁ : ℂ) * (x : ℂ) * Complex.I) *
            Complex.exp ((a₂ : ℂ) * (x : ℂ) * Complex.I)) *
          (Complex.exp (((k - 1 - a₁ : ℤ) : ℂ) * (y : ℂ) * Complex.I) *
            Complex.exp (((l - 1 - a₂ : ℤ) : ℂ) * (y : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hx, hy]
  have hxy : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..(2 * Real.pi), rkPoly k x y * rkPoly l x y) =
        (rkSign k * rkSign l) * ∑ a₁ ∈ rkCoeffSet k, ∑ a₂ ∈ rkCoeffSet l,
          ((if a₁ + a₂ = 0 then (2 * Real.pi : ℂ) else 0) *
            Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I)) := by
    intro y
    simp_rw [hexpand _ y, intervalIntegral.integral_const_mul]; congr 1
    have hint1 : ∀ a₁ ∈ rkCoeffSet k, IntervalIntegrable (fun x : ℝ ↦
        ∑ a₂ ∈ rkCoeffSet l, Complex.exp (((a₁ + a₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I) *
          Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I))
        MeasureTheory.volume 0 (2 * Real.pi) := fun a₁ _ ↦ by
      rw [show (fun x : ℝ ↦ ∑ a₂ ∈ rkCoeffSet l,
          Complex.exp (((a₁ + a₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I) *
            Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I)) =
          ∑ a₂ ∈ rkCoeffSet l, fun x : ℝ ↦
            Complex.exp (((a₁ + a₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I) *
              Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I) by
        ext x; simp]
      exact IntervalIntegrable.sum _ fun _ _ ↦ (intervalIntegrable_exp_int_mul_I _).mul_const _
    rw [intervalIntegral.integral_finsetSum hint1]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    have hint2 : ∀ a₂ ∈ rkCoeffSet l, IntervalIntegrable (fun x : ℝ ↦
        Complex.exp (((a₁ + a₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I) *
          Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I))
        MeasureTheory.volume 0 (2 * Real.pi) := fun _ _ ↦
      (intervalIntegrable_exp_int_mul_I _).mul_const _
    rw [intervalIntegral.integral_finsetSum hint2]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, integral_exp_int_mul_I]
  simp_rw [hxy, intervalIntegral.integral_const_mul]
  have hint_outer : ∀ a₁ ∈ rkCoeffSet k, IntervalIntegrable (fun y : ℝ ↦
      ∑ a₂ ∈ rkCoeffSet l, (if a₁ + a₂ = 0 then (2 * Real.pi : ℂ) else 0) *
        Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I))
      MeasureTheory.volume 0 (2 * Real.pi) := fun a₁ _ ↦ by
    rw [show (fun y : ℝ ↦ ∑ a₂ ∈ rkCoeffSet l,
        (if a₁ + a₂ = 0 then (2 * Real.pi : ℂ) else 0) *
          Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I)) =
        ∑ a₂ ∈ rkCoeffSet l, fun y : ℝ ↦
          (if a₁ + a₂ = 0 then (2 * Real.pi : ℂ) else 0) *
            Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I) by
      ext y; simp]
    exact IntervalIntegrable.sum _ fun _ _ ↦ (intervalIntegrable_exp_int_mul_I _).const_mul _
  rw [intervalIntegral.integral_finsetSum hint_outer]
  have houter : (∑ a₁ ∈ rkCoeffSet k, ∫ y in (0 : ℝ)..(2 * Real.pi), ∑ a₂ ∈ rkCoeffSet l,
        (if a₁ + a₂ = 0 then (2 * Real.pi : ℂ) else 0) *
          Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I)) =
      (4 * Real.pi ^ 2 : ℂ) * ∑ a₁ ∈ rkCoeffSet k, ∑ a₂ ∈ rkCoeffSet l,
        if a₁ + a₂ = 0 ∧ k - 1 - a₁ + (l - 1 - a₂) = 0 then (1 : ℂ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    have hint_inner : ∀ a₂ ∈ rkCoeffSet l, IntervalIntegrable (fun y : ℝ ↦
        (if a₁ + a₂ = 0 then (2 * Real.pi : ℂ) else 0) *
          Complex.exp (((k - 1 - a₁ + (l - 1 - a₂) : ℤ) : ℂ) * (y : ℂ) * Complex.I))
        MeasureTheory.volume 0 (2 * Real.pi) := fun _ _ ↦
      (intervalIntegrable_exp_int_mul_I _).const_mul _
    rw [intervalIntegral.integral_finsetSum hint_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    split_ifs <;> simp_all; ring
  have hpi4 : (4 * Real.pi ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (4 : ℝ) * Real.pi ^ 2 ≠ 0)
  rw [houter,
    show (1 / (4 * Real.pi ^ 2 : ℂ)) * ((rkSign k * rkSign l) * ((4 * Real.pi ^ 2 : ℂ) *
        ∑ a₁ ∈ rkCoeffSet k, ∑ a₂ ∈ rkCoeffSet l,
          if a₁ + a₂ = 0 ∧ k - 1 - a₁ + (l - 1 - a₂) = 0 then (1 : ℂ) else 0)) =
      (rkSign k * rkSign l) * ((1 / (4 * Real.pi ^ 2 : ℂ) * (4 * Real.pi ^ 2 : ℂ)) *
        ∑ a₁ ∈ rkCoeffSet k, ∑ a₂ ∈ rkCoeffSet l,
          if a₁ + a₂ = 0 ∧ k - 1 - a₁ + (l - 1 - a₂) = 0 then (1 : ℂ) else 0) by ring,
    one_div_mul_cancel hpi4, one_mul]
  split_ifs with hkl
  · obtain rfl : l = 2 - k := by omega
    have hcond : ∀ a₁ a₂ : ℤ,
        (a₁ + a₂ = 0 ∧ k - 1 - a₁ + (2 - k - 1 - a₂) = 0) ↔ a₂ = -a₁ := fun a₁ a₂ ↦ by omega
    simp_rw [hcond, Finset.sum_ite_eq', ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have hk_not : ¬ 0 ≤ k := by omega
      have h2k_nn : 0 ≤ 2 - k := by omega
      simp only [rkSign, rkCoeffSet, hk_not, h2k_nn, ite_true, ite_false]
      have hfilt : (Finset.Ico k 0).filter (fun a₁ : ℤ ↦ -a₁ ∈ Finset.Ico 0 (2 - k)) =
          Finset.Ico k 0 :=
        Finset.filter_eq_self.mpr fun a₁ ha₁ ↦ by rw [Finset.mem_Ico] at ha₁ ⊢; omega
      rw [hfilt, Int.card_Ico,
        show ((0 - k).toNat : ℂ) = (-k : ℤ) by
          exact_mod_cast (by omega : ((0 - k).toNat : ℤ) = -k),
        show |(k : ℝ) - 1| = 1 - (k : ℝ) by
          rw [abs_of_neg (by exact_mod_cast (by omega : k - 1 < 0))]; ring]
      push_cast; ring
    · simp [rkSign, rkCoeffSet]
    · rcases lt_trichotomy k 2 with hk1 | rfl | hk2
      · obtain rfl : k = 1 := by omega
        rw [show (2 - 1 : ℤ) = 1 by norm_num]
        have hfilt : ({a ∈ rkCoeffSet 1 | -a ∈ rkCoeffSet 1} : Finset ℤ) = {0} := by
          ext a
          simp only [rkCoeffSet, Int.reduceLE, ite_true, Finset.mem_filter, Finset.mem_Ico,
            Finset.mem_singleton]
          omega
        rw [hfilt, Finset.card_singleton,
          show rkSign 1 = 1 from by simp [rkSign]]
        norm_num
      · rw [show (2 - 2 : ℤ) = 0 by norm_num]
        have hfilt : ({a ∈ rkCoeffSet 2 | -a ∈ rkCoeffSet 0} : Finset ℤ) = ∅ := by
          ext a; simp [rkCoeffSet]
        rw [hfilt, Finset.card_empty]
        norm_num
      · have hk_nn : 0 ≤ k := by omega
        have h2k_neg : ¬ 0 ≤ 2 - k := by omega
        simp only [rkSign, rkCoeffSet, hk_nn, h2k_neg, ite_true, ite_false]
        have hfilt : (Finset.Ico 0 k).filter (fun a₁ : ℤ ↦ -a₁ ∈ Finset.Ico (2 - k) 0) =
            Finset.Ico 1 (k - 1) := by
          ext a₁; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hfilt, Int.card_Ico,
          show ((k - 1 - 1).toNat : ℂ) = ((k - 2 : ℤ) : ℂ) by
            exact_mod_cast (by omega : ((k - 1 - 1).toNat : ℤ) = k - 2),
          show |(k : ℝ) - 1| = (k : ℝ) - 1 by
            exact abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ k - 1))]
        push_cast; ring
  · have hzero : ∀ a₁ a₂ : ℤ, ¬ (a₁ + a₂ = 0 ∧ k - 1 - a₁ + (l - 1 - a₂) = 0) :=
      fun a₁ a₂ ⟨h1, h2⟩ ↦ hkl (by omega)
    simp [hzero]

end Papers.arxiv_2603_07088
