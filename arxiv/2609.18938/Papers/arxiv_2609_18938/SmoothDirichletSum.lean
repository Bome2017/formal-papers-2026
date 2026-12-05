module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiyu Yang, Shengbo Zhao, "An Omega result
   for partial sums of the Riemann zeta function", arXiv:2609.18938,
   https://arxiv.org/abs/2609.18938. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.Dickman
public import Papers.arxiv_2609_18938.Resonator

import PaperLib.NumberTheory.SmoothNumbers.UniformAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Partial Summation and Dickman Approximations for Resonator Dirichlet Sums

This module formalizes the resonator Dirichlet partial sums
$D_N = \sum_{k \le N} r_X(k) k^{-1}$ and $D_N(\sigma) = \sum_{k \le N} r_X(k) k^{-\sigma}$,
their partial summation identities in terms of the smooth weighted sum $\mathcal{A}(t, X)$,
uniform Dickman--de Bruijn approximations for $\mathcal{A}(t, X)$ and
$\Psi(t, X) - \mathcal{A}(t, X)$, and the asymptotic evaluation of $D_N$ and $D_N(\sigma)$
from Yang and Zhao (`arXiv:2609.18938`).

## Main declarations

* `resonatorDirichletSum`, `resonatorDirichletSum_def`, `resonatorDirichletSumSigma`,
  `resonatorDirichletSumSigma_def`, `resonatorDirichletSumSigma_one`,
  `resonatorDirichletSum_eq_sum_smoothUpToReal`: resonator Dirichlet partial sums $D_N$ and
  $D_N(\sigma)$, specialization at $\sigma = 1$, and restriction to $X$-smooth integers.
* `resonatorDirichletSumSigma_eq_mul_add_integral`, `resonatorDirichletSum_eq_div_add_integral`:
  partial summation identities expressing $D_N(\sigma)$ and $D_N$ via $\mathcal{A}(t, X)$.
* `exists_abs_resonatorSmoothSum_sub_card_le`,
  `exists_abs_resonatorSmoothSum_sub_mul_dickmanRho_le`: uniform bounds for
  $\mathcal{A}(t, X) - \Psi(t, X)$ and $\mathcal{A}(t, X) - t \rho(\log t / \log X)$.
* `integral_dickmanRho_log_div_eq`,
  `exists_abs_resonatorDirichletSum_sub_log_mul_integral_le`,
  `exists_abs_resonatorDirichletSumSigma_sub_le`: logarithmic change of variables and uniform
  Dickman integral approximations for $D_N$ and $D_N(\sigma)$.

## Source correspondence

* Section 3 (, lines 342--475, `\eqref{DNeq}`, `\eqref{APapproximate}`,
  `\eqref{Aapproximate}`, `\eqref{Dfinal}`): `resonatorDirichletSum`,
  `resonatorDirichletSum_eq_sum_smoothUpToReal`, `resonatorDirichletSum_eq_div_add_integral`,
  `exists_abs_resonatorSmoothSum_sub_card_le`,
  `exists_abs_resonatorSmoothSum_sub_mul_dickmanRho_le`, `integral_dickmanRho_log_div_eq`,
  `exists_abs_resonatorDirichletSum_sub_log_mul_integral_le`.
* Section 4 (, line 491, critical-strip analogue):
  `resonatorDirichletSumSigma`, `resonatorDirichletSumSigma_eq_mul_add_integral`,
  `exists_abs_resonatorDirichletSumSigma_sub_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set intervalIntegral
open scoped Topology

namespace Papers.arxiv_2609_18938

/-! ### 1. Resonator Dirichlet Partial Sums $D_N$ and $D_N(\sigma)$ -/

/-- The resonator Dirichlet partial sum $D_N = \sum_{1 \le k \le \lfloor N \rfloor_+} r_X(k) / k$.
-/
noncomputable def resonatorDirichletSum (X N : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, resonatorCoeff X k / (k : ℝ)

/-- Definitional unfolding of `resonatorDirichletSum`. -/
theorem resonatorDirichletSum_def (X N : ℝ) :
    resonatorDirichletSum X N = ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, resonatorCoeff X k / (k : ℝ) := by
  rfl

/-- The $\sigma$-line resonator Dirichlet partial sum
$D_N(\sigma) = \sum_{1 \le k \le \lfloor N \rfloor_+} r_X(k) k^{-\sigma}$. -/
noncomputable def resonatorDirichletSumSigma (X σ N : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, resonatorCoeff X k * (k : ℝ) ^ (-σ)

/-- Definitional unfolding of `resonatorDirichletSumSigma`. -/
theorem resonatorDirichletSumSigma_def (X σ N : ℝ) :
    resonatorDirichletSumSigma X σ N =
      ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, resonatorCoeff X k * (k : ℝ) ^ (-σ) := by
  rfl

/-- Specialization of `resonatorDirichletSumSigma` to $\sigma = 1$. -/
@[simp, grind =]
theorem resonatorDirichletSumSigma_one (X N : ℝ) :
    resonatorDirichletSumSigma X 1 N = resonatorDirichletSum X N := by
  rw [resonatorDirichletSumSigma_def, resonatorDirichletSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.rpow_neg_one, div_eq_mul_inv]

/-- For $X \ge 0$, `resonatorDirichletSum X N` restricts to $X$-smooth integers up to $N$ since
$r_X(k) = 0$ whenever $P^+(k) > X$. -/
theorem resonatorDirichletSum_eq_sum_smoothUpToReal {X N : ℝ} (hX : 0 ≤ X) :
    resonatorDirichletSum X N =
      ∑ k ∈ Nat.smoothUpToReal N X, resonatorCoeff X k / (k : ℝ) := by
  rw [resonatorDirichletSum_def, Nat.smoothUpToReal_eq_factoredNumbersIcc hX]
  refine (Finset.sum_subset (fun n hn ↦ Finset.mem_Icc.mpr (Nat.mem_factoredNumbersIcc.mp hn).1)
    fun n hn hnot ↦ ?_).symm
  rw [Nat.mem_factoredNumbersIcc, not_and] at hnot
  rcases Finset.not_subset.mp (hnot (Finset.mem_Icc.mp hn)) with ⟨p, hp_fac, hp_not⟩
  have hp_gt_fl : ⌊X⌋₊ < p := by
    by_contra hle
    exact hp_not (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, Nat.prime_of_mem_primeFactors hp_fac⟩)
  rw [resonatorCoeff_eq_zero_of_exists_prime_gt ⟨p, hp_fac, Nat.lt_of_floor_lt hp_gt_fl⟩, zero_div]

/-! ### 2. Partial Summation Identities -/

private lemma intervalIntegrable_rpow_on_Icc {p a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume a b :=
  (continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc a b) ↦
    Or.inl (ha.trans_le ht.1).ne').intervalIntegrable_of_Icc hab

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_rpow_neg_sub_one_eq {σ a b : ℝ} (hσ : σ ≠ 0) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ (-σ - 1) = (a ^ (-σ) - b ^ (-σ)) / σ := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -(x ^ (-σ) / σ)) (t ^ (-σ - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    refine (((Real.hasDerivAt_rpow_const (p := -σ)
      (Or.inl (ha.trans_le ht.1).ne')).div_const σ).neg).congr_deriv ?_
    field_simp [hσ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_rpow_on_Icc ha hab)]
  ring

private lemma intervalIntegrable_indicator_Ici_rpow {k N p : ℝ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    IntervalIntegrable (Set.indicator (Set.Ici k) (fun t : ℝ ↦ t ^ p)) volume 1 N ∧
      (∫ t in (1 : ℝ)..N, Set.indicator (Set.Ici k) (fun t : ℝ ↦ t ^ p) t) =
        ∫ t in k..N, t ^ p := by
  let g : ℝ → ℝ := fun t ↦ t ^ p
  let f : ℝ → ℝ := Set.indicator (Set.Ici k) g
  have hf_left : IntervalIntegrable f volume 1 k := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hk1, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact integrableOn_zero.congr_fun (fun t ht ↦ by simp [f, not_le.mpr ht.2]) measurableSet_Ioo
  have hg_right : IntervalIntegrable g volume k N :=
    intervalIntegrable_rpow_on_Icc (zero_lt_one.trans_le hk1) hkN
  have hf_right : IntervalIntegrable f volume k N := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hkN] at hg_right ⊢
    exact hg_right.congr_fun (fun t ht ↦ by simp [f, ht.1.le]) measurableSet_Ioc
  refine ⟨hf_left.trans hf_right, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_left hf_right]
  have hleft : ∫ t in (1 : ℝ)..k, f t = 0 := by
    rw [intervalIntegral.integral_of_le hk1, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
        (fun t ht ↦ by simp [f, not_le.mpr ht.2] : Set.EqOn f (fun _ ↦ 0) (Set.Ioo 1 k)),
      MeasureTheory.integral_zero]
  have hright : ∫ t in k..N, f t = ∫ t in k..N, g t := by
    rw [intervalIntegral.integral_of_le hkN, intervalIntegral.integral_of_le hkN]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [f, ht.1.le]
  rw [hleft, hright, zero_add]

private lemma resonatorSmoothSum_mul_rpow_eq_sum_indicator {X N p : ℝ} (hX : 0 ≤ X) (hN : 1 ≤ N) :
    ∀ t ∈ Set.uIcc (1 : ℝ) N,
      resonatorSmoothSum t X * t ^ p =
        ∑ k ∈ Finset.Icc 1 ⌊N⌋₊,
          resonatorCoeff X k * Set.indicator (Set.Ici (k : ℝ)) (fun s : ℝ ↦ s ^ p) t := by
  intro t ht
  rw [Set.uIcc_of_le hN] at ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht.1
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hfilt : (Finset.Icc 1 ⌊N⌋₊).filter (fun k : ℕ ↦ (k : ℝ) ≤ t) = Finset.Icc 1 ⌊t⌋₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hk1, _⟩, hkt⟩ ↦ ⟨hk1, (Nat.le_floor_iff ht0).mpr hkt⟩, fun ⟨hk1, hkt⟩ ↦ ?_⟩
    have hkr : (k : ℝ) ≤ t := (Nat.le_floor_iff ht0).mp hkt
    exact ⟨⟨hk1, (Nat.le_floor_iff hN0).mpr (hkr.trans ht.2)⟩, hkr⟩
  calc resonatorSmoothSum t X * t ^ p
      = (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, resonatorCoeff X k) * t ^ p := by
        rw [resonatorSmoothSum_eq_sum_Icc hX]
    _ = (∑ k ∈ Finset.Icc 1 ⌊N⌋₊, if (k : ℝ) ≤ t then resonatorCoeff X k else 0) * t ^ p := by
        rw [← hfilt, Finset.sum_filter]
    _ = ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, (if (k : ℝ) ≤ t then resonatorCoeff X k else 0) * t ^ p :=
        Finset.sum_mul _ _ _
    _ = ∑ k ∈ Finset.Icc 1 ⌊N⌋₊,
          resonatorCoeff X k * Set.indicator (Set.Ici (k : ℝ)) (fun s : ℝ ↦ s ^ p) t :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp only [Set.indicator_apply, Set.mem_Ici]; split_ifs <;> ring

private lemma intervalIntegrable_resonatorSmoothSum_mul_rpow {X N p : ℝ} (hX : 0 ≤ X)
    (hN : 1 ≤ N) :
    IntervalIntegrable (fun t : ℝ ↦ resonatorSmoothSum t X * t ^ p) volume 1 N := by
  let f : ℕ → ℝ → ℝ := fun k t ↦
    resonatorCoeff X k * Set.indicator (Set.Ici (k : ℝ)) (fun s : ℝ ↦ s ^ p) t
  have hsum : IntervalIntegrable (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, f k t) volume 1 N := by
    refine intervalIntegrable_finset_sum _ fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkN' : (k : ℝ) ≤ N := (Nat.cast_le.mpr hkN).trans (Nat.floor_le (zero_le_one.trans hN))
    exact (intervalIntegrable_indicator_Ici_rpow hk1' hkN').1.const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hN] at hsum ⊢
  refine hsum.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  exact (resonatorSmoothSum_mul_rpow_eq_sum_indicator hX hN t
    (by rw [Set.uIcc_of_le hN]; exact ⟨ht.1.le, ht.2⟩)).symm

/-- Partial summation identity for the $\sigma$-line resonator Dirichlet partial sum $D_N(\sigma)$:
for $X \ge 0$, $\sigma > 0$, and $N \ge 1$,
$D_N(\sigma) = \mathcal{A}(N, X) N^{-\sigma} +
  \sigma \int_1^N \mathcal{A}(t, X) t^{-\sigma - 1}\,\mathrm{d}t$. -/
theorem resonatorDirichletSumSigma_eq_mul_add_integral {X σ N : ℝ} (hX : 0 ≤ X) (hσ : 0 < σ)
    (hN : 1 ≤ N) :
    resonatorDirichletSumSigma X σ N =
      resonatorSmoothSum N X * N ^ (-σ) +
        σ * ∫ t in (1 : ℝ)..N, resonatorSmoothSum t X * t ^ (-σ - 1) := by
  let f : ℕ → ℝ → ℝ := fun k t ↦
    resonatorCoeff X k * Set.indicator (Set.Ici (k : ℝ)) (fun s : ℝ ↦ s ^ (-σ - 1)) t
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊N⌋₊,
      IntervalIntegrable (f k) volume 1 N ∧
        resonatorCoeff X k * (k : ℝ) ^ (-σ) =
          resonatorCoeff X k * N ^ (-σ) + σ * ∫ t in (1 : ℝ)..N, f k t := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkN' : (k : ℝ) ≤ N := (Nat.cast_le.mpr hkN).trans (Nat.floor_le (zero_le_one.trans hN))
    obtain ⟨hint, hind⟩ := intervalIntegrable_indicator_Ici_rpow (p := -σ - 1) hk1' hkN'
    refine ⟨hint.const_mul _, ?_⟩
    have hk_eq : (k : ℝ) ^ (-σ) = N ^ (-σ) + σ * ∫ t in (k : ℝ)..N, t ^ (-σ - 1) := by
      rw [integral_rpow_neg_sub_one_eq hσ.ne' (zero_lt_one.trans_le hk1') hkN',
        mul_div_cancel₀ _ hσ.ne']
      ring
    rw [hk_eq, ← hind, mul_add]
    have hmul : resonatorCoeff X k * (σ * ∫ t in (1 : ℝ)..N,
          Set.indicator (Set.Ici (k : ℝ)) (fun s : ℝ ↦ s ^ (-σ - 1)) t) =
        σ * ∫ t in (1 : ℝ)..N, f k t := by
      dsimp [f]; rw [intervalIntegral.integral_const_mul]; ring
    linarith
  have hint_eq : (∫ t in (1 : ℝ)..N, resonatorSmoothSum t X * t ^ (-σ - 1)) =
      ∑ k ∈ Finset.Icc 1 ⌊N⌋₊, ∫ t in (1 : ℝ)..N, f k t := by
    rw [intervalIntegral.integral_congr (resonatorSmoothSum_mul_rpow_eq_sum_indicator hX hN),
      intervalIntegral_finset_sum _ fun k hk ↦ (hterm k hk).1]
  rw [resonatorDirichletSumSigma_def, Finset.sum_congr rfl fun k hk ↦ (hterm k hk).2,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← resonatorSmoothSum_eq_sum_Icc hX,
    ← Finset.mul_sum, hint_eq]

/-- Partial summation identity for the $1$-line resonator Dirichlet partial sum $D_N$: for
$X \ge 0$ and $N \ge 1$,
$D_N = \frac{\mathcal{A}(N, X)}{N} + \int_1^N \frac{\mathcal{A}(t, X)}{t^2}\,\mathrm{d}t$. -/
theorem resonatorDirichletSum_eq_div_add_integral {X N : ℝ} (hX : 0 ≤ X) (hN : 1 ≤ N) :
    resonatorDirichletSum X N =
      resonatorSmoothSum N X / N + ∫ t in (1 : ℝ)..N, resonatorSmoothSum t X / t ^ 2 := by
  have h := resonatorDirichletSumSigma_eq_mul_add_integral hX zero_lt_one hN
  rw [resonatorDirichletSumSigma_one, Real.rpow_neg_one, ← div_eq_mul_inv, one_mul] at h
  have hcongr : (∫ t in (1 : ℝ)..N, resonatorSmoothSum t X * t ^ (-(1 : ℝ) - 1)) =
      ∫ t in (1 : ℝ)..N, resonatorSmoothSum t X / t ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hN] at ht
    rw [show -(1 : ℝ) - 1 = -(2 : ℝ) by ring, Real.rpow_neg (zero_le_one.trans ht.1),
      Real.rpow_two, div_eq_mul_inv]
  rwa [hcongr] at h

/-! ### 3. Uniform Smooth Approximations -/

private lemma resonatorSmoothSum_le_self {x y : ℝ} (hx : 0 ≤ x) :
    resonatorSmoothSum x y ≤ x := by
  have hsub : Nat.smoothUpToReal x y ⊆ Finset.Icc 1 ⌊x⌋₊ := fun d hd ↦
    Finset.mem_Icc.mpr (Nat.mem_smoothUpToReal.mp hd).1
  calc resonatorSmoothSum x y
      ≤ ((Nat.smoothUpToReal x y).card : ℝ) := resonatorSmoothSum_le_card_smoothUpToReal x y
    _ ≤ ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

/-- Uniform relative approximation between $\mathcal{A}(t, X)$ and $\Psi(t, X)$ for
$1 \le t \le X^B$ when $X$ is sufficiently large in terms of $B \ge 1$. -/
theorem exists_abs_resonatorSmoothSum_sub_card_le {B : ℝ} (hB : 1 ≤ B) :
    ∃ X₀ ≥ (2 : ℝ), ∃ C > 0, ∀ X ≥ X₀, ∀ t : ℝ, 1 ≤ t → t ≤ X ^ B →
      |resonatorSmoothSum t X - ((Nat.smoothUpToReal t X).card : ℝ)| ≤
        C * (((Nat.smoothUpToReal t X).card : ℝ) / Real.log X) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := Nat.exists_abs_card_smoothUpToReal_sub_mul_dickmanRho_le_div_log
  have hrho_pos : 0 < dickmanRho B := dickmanRho_pos B
  let X₀ : ℝ := max 2 (Real.exp (2 * C₁ / dickmanRho B))
  let C : ℝ := 6 * B / dickmanRho B
  have hC_pos : 0 < C := div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hB)) hrho_pos
  refine ⟨X₀, le_max_left _ _, C, hC_pos, fun X hX t ht1 htB ↦ ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hdiff_nn : 0 ≤ ((Nat.smoothUpToReal t X).card : ℝ) - resonatorSmoothSum t X :=
    sub_nonneg.mpr (resonatorSmoothSum_le_card_smoothUpToReal t X)
  have hdiff_le : |resonatorSmoothSum t X - ((Nat.smoothUpToReal t X).card : ℝ)| ≤
      3 * t / Real.log X := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact card_smoothUpToReal_sub_resonatorSmoothSum_le_div_log (zero_le_one.trans ht1) hX2
  rcases le_or_gt t X with htX | hXt
  · have ht_le_card : t ≤ 2 * ((Nat.smoothUpToReal t X).card : ℝ) := by
      rw [Nat.card_smoothUpToReal_of_le htX]
      have hfl1 : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff t).mpr ht1
      linarith [Nat.lt_floor_add_one t]
    have h6_le_C : 6 ≤ C := by
      have h1 : (6 : ℝ) ≤ 6 * B := by linarith
      have h2 : (6 : ℝ) * B ≤ 6 * B / dickmanRho B :=
        (le_div_iff₀ hrho_pos).mpr (mul_le_of_le_one_right (by positivity) (dickmanRho_le_one B))
      exact h1.trans h2
    calc |resonatorSmoothSum t X - ((Nat.smoothUpToReal t X).card : ℝ)|
        ≤ 3 * t / Real.log X := hdiff_le
      _ ≤ 6 * (((Nat.smoothUpToReal t X).card : ℝ) / Real.log X) := by
          have := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_le_card (by norm_num : (0 : ℝ) ≤ 3)) hlogX_pos.le
          linarith [show 3 * (2 * ((Nat.smoothUpToReal t X).card : ℝ)) / Real.log X =
            6 * (((Nat.smoothUpToReal t X).card : ℝ) / Real.log X) by ring]
      _ ≤ C * (((Nat.smoothUpToReal t X).card : ℝ) / Real.log X) := by gcongr
  · have hlogX_ge : 2 * C₁ / dickmanRho B ≤ Real.log X := by
      have h := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX)
      rwa [Real.log_exp] at h
    have hC₁_div : C₁ / Real.log X ≤ dickmanRho B / 2 := by
      rw [div_le_iff₀ hlogX_pos]
      have hmul := mul_le_mul_of_nonneg_right hlogX_ge hrho_pos.le
      rw [div_mul_cancel₀ _ hrho_pos.ne'] at hmul
      linarith
    have hu_le : Real.log t / Real.log X ≤ B := by
      rw [div_le_iff₀ hlogX_pos, ← Real.log_rpow hX_pos]
      exact Real.log_le_log (zero_lt_one.trans_le ht1) htB
    have hten := hC₁ t X hX2 hXt.le
    have hcard_lb : (dickmanRho B / 2) * t ≤ ((Nat.smoothUpToReal t X).card : ℝ) := by
      have h1 : t * dickmanRho B ≤ t * dickmanRho (Real.log t / Real.log X) :=
        mul_le_mul_of_nonneg_left (antitone_dickmanRho hu_le) (zero_le_one.trans ht1)
      have h2 : C₁ * (t / Real.log X) ≤ (dickmanRho B / 2) * t := by
        calc C₁ * (t / Real.log X) = (C₁ / Real.log X) * t := by ring
          _ ≤ (dickmanRho B / 2) * t :=
              mul_le_mul_of_nonneg_right hC₁_div (zero_le_one.trans ht1)
      linarith [(abs_le.mp hten).1]
    have ht_le_card : t ≤ (2 / dickmanRho B) * ((Nat.smoothUpToReal t X).card : ℝ) := by
      calc t = (2 / dickmanRho B) * ((dickmanRho B / 2) * t) := by field_simp [hrho_pos.ne']
        _ ≤ (2 / dickmanRho B) * ((Nat.smoothUpToReal t X).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_lb (by positivity)
    have h6_le_C : 6 / dickmanRho B ≤ C :=
      div_le_div_of_nonneg_right (by linarith) hrho_pos.le
    calc |resonatorSmoothSum t X - ((Nat.smoothUpToReal t X).card : ℝ)|
        ≤ 3 * t / Real.log X := hdiff_le
      _ ≤ (6 / dickmanRho B) * (((Nat.smoothUpToReal t X).card : ℝ) / Real.log X) := by
          have := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_le_card (by norm_num : (0 : ℝ) ≤ 3)) hlogX_pos.le
          linarith [show 3 * ((2 / dickmanRho B) * ((Nat.smoothUpToReal t X).card : ℝ)) /
            Real.log X = (6 / dickmanRho B) * (((Nat.smoothUpToReal t X).card : ℝ) / Real.log X)
            by ring]
      _ ≤ C * (((Nat.smoothUpToReal t X).card : ℝ) / Real.log X) := by gcongr

/-- Uniform Dickman--de Bruijn approximation for the smooth weighted sum $\mathcal{A}(t, X)$:
there exists an absolute constant $C > 0$ such that for all $X \ge 2$ and $t \ge 1$,
$\lvert \mathcal{A}(t, X) - t \rho(\log t / \log X) \rvert \le C (t / \log X) + 1$. -/
theorem exists_abs_resonatorSmoothSum_sub_mul_dickmanRho_le :
    ∃ C > 0, ∀ X ≥ (2 : ℝ), ∀ t ≥ (1 : ℝ),
      |resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)| ≤
        C * (t / Real.log X) + 1 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := Nat.exists_abs_card_smoothUpToReal_sub_mul_dickmanRho_le_div_log
  refine ⟨3 + C₁, by linarith, fun X hX t ht1 ↦ ?_⟩
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hdiff_nn : 0 ≤ ((Nat.smoothUpToReal t X).card : ℝ) - resonatorSmoothSum t X :=
    sub_nonneg.mpr (resonatorSmoothSum_le_card_smoothUpToReal t X)
  have h1 : |resonatorSmoothSum t X - ((Nat.smoothUpToReal t X).card : ℝ)| ≤ 3 * (t / Real.log X) :=
    by
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn, ← mul_div_assoc]
    exact card_smoothUpToReal_sub_resonatorSmoothSum_le_div_log (zero_le_one.trans ht1) hX
  have h2 : |((Nat.smoothUpToReal t X).card : ℝ) - t * dickmanRho (Real.log t / Real.log X)| ≤
      C₁ * (t / Real.log X) + 1 := by
    rcases le_or_gt t X with htX | hXt
    · have hle1 := Nat.abs_card_smoothUpToReal_sub_mul_dickmanRho_le_one_of_le
        (zero_lt_one.trans_le ht1) (by linarith : 1 < X) htX
      have hC₁_nn : 0 ≤ C₁ * (t / Real.log X) := by positivity
      linarith
    · linarith [hC₁ t X hX hXt.le]
  have htri : |resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)| ≤
      |resonatorSmoothSum t X - ((Nat.smoothUpToReal t X).card : ℝ)| +
        |((Nat.smoothUpToReal t X).card : ℝ) - t * dickmanRho (Real.log t / Real.log X)| := by
    simpa [sub_eq_add_neg, add_assoc] using abs_add_le
      (resonatorSmoothSum t X - ((Nat.smoothUpToReal t X).card : ℝ))
      (((Nat.smoothUpToReal t X).card : ℝ) - t * dickmanRho (Real.log t / Real.log X))
  linarith

/-! ### 4. Logarithmic Change of Variables and Main Asymptotics for $D_N$ and $D_N(\sigma)$ -/

private lemma intervalIntegrable_dickmanRho_log_div {X N : ℝ} (hN : 1 ≤ N) :
    IntervalIntegrable (fun t : ℝ ↦ dickmanRho (Real.log t / Real.log X) / t) volume 1 N := by
  refine (ContinuousOn.div (continuous_dickmanRho.comp_continuousOn ?_) continuousOn_id
    fun t (ht : t ∈ Set.uIcc 1 N) ↦ by
      rw [Set.uIcc_of_le hN] at ht; exact (zero_lt_one.trans_le ht.1).ne').intervalIntegrable
  rw [Set.uIcc_of_le hN]
  exact (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc 1 N) ↦
    (zero_lt_one.trans_le ht.1).ne').div_const _

/-- Change-of-variables identity: for $X > 1$ and $N \ge 1$,
$\int_1^N \frac{\rho(\log t / \log X)}{t}\,\mathrm{d}t
  = \log X \int_0^{\log N / \log X} \rho(u)\,\mathrm{d}u$. -/
theorem integral_dickmanRho_log_div_eq {X N : ℝ} (hX : 1 < X) (hN : 1 ≤ N) :
    ∫ t in (1 : ℝ)..N, dickmanRho (Real.log t / Real.log X) / t =
      Real.log X * ∫ u in (0 : ℝ)..(Real.log N / Real.log X), dickmanRho u := by
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX
  let R : ℝ → ℝ := fun z ↦ ∫ u in (0 : ℝ)..z, dickmanRho u
  have hR_deriv : ∀ z : ℝ, HasDerivAt R (dickmanRho z) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right (continuous_dickmanRho.intervalIntegrable 0 z)
      (continuous_dickmanRho.stronglyMeasurableAtFilter volume (𝓝 z))
      continuous_dickmanRho.continuousAt
  let F : ℝ → ℝ := fun t ↦ Real.log X * R (Real.log t / Real.log X)
  have hF_deriv : ∀ t ∈ Set.uIcc (1 : ℝ) N,
      HasDerivAt F (dickmanRho (Real.log t / Real.log X) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hN] at ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    have hinner : HasDerivAt (fun s : ℝ ↦ Real.log s / Real.log X) (t⁻¹ / Real.log X) t :=
      (Real.hasDerivAt_log ht_pos.ne').div_const (Real.log X)
    refine (((hR_deriv _).comp t hinner).const_mul (Real.log X)).congr_deriv ?_
    field_simp [ht_pos.ne', hlogX_pos.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (intervalIntegrable_dickmanRho_log_div hN)
  have hF1 : F 1 = 0 := by simp [F, R]
  rw [hftc, hF1, sub_zero]

private lemma intervalIntegrable_inv_Icc_one {N : ℝ} (hN : 1 ≤ N) :
    IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 N :=
  (continuousOn_id.inv₀ fun t (ht : t ∈ Set.uIcc 1 N) ↦ by
    rw [Set.uIcc_of_le hN] at ht; exact (zero_lt_one.trans_le ht.1).ne').intervalIntegrable

private lemma intervalIntegrable_one_div_sq {N : ℝ} (hN : 1 ≤ N) :
    IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / t ^ 2) volume 1 N :=
  (ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) fun t (ht : t ∈ Set.uIcc 1 N) ↦ by
    rw [Set.uIcc_of_le hN] at ht; exact pow_ne_zero 2 (zero_lt_one.trans_le ht.1).ne'
    ).intervalIntegrable

/-- Uniform Dickman integral evaluation of $D_N$: for $B \ge 1$, there exists $C > 0$ such that
for all $X \ge 2$ and $1 \le N \le X^B$,
$\bigl\lvert D_N - \log X \int_0^{\log N / \log X} \rho(u)\,\mathrm{d}u \bigr\rvert \le C$. -/
theorem exists_abs_resonatorDirichletSum_sub_log_mul_integral_le {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > 0, ∀ X ≥ (2 : ℝ), ∀ N : ℝ, 1 ≤ N → N ≤ X ^ B →
      |resonatorDirichletSum X N -
          Real.log X * ∫ u in (0 : ℝ)..(Real.log N / Real.log X), dickmanRho u| ≤ C := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_resonatorSmoothSum_sub_mul_dickmanRho_le
  refine ⟨C₁ * B + 2, by positivity, fun X hX N hN1 hNB ↦ ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 < X := by linarith
  have hX_pos : 0 < X := by linarith
  have hN_pos : 0 < N := zero_lt_one.trans_le hN1
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hA_int : IntervalIntegrable (fun t : ℝ ↦ resonatorSmoothSum t X / t ^ 2) volume 1 N := by
    have hmul := intervalIntegrable_resonatorSmoothSum_mul_rpow (p := -(2 : ℝ)) hX0 hN1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hN1] at hmul ⊢
    refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (zero_le_one.trans ht.1.le),
      Real.rpow_natCast, div_eq_mul_inv]
  have hrho_int := intervalIntegrable_dickmanRho_log_div (X := X) hN1
  have hinv_int := intervalIntegrable_inv_Icc_one hN1
  have hsq_int := intervalIntegrable_one_div_sq hN1
  have hAN_bnd : |resonatorSmoothSum N X / N| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (resonatorSmoothSum_nonneg N X) hN_pos.le)]
    exact (div_le_one hN_pos).mpr (resonatorSmoothSum_le_self hN_pos.le)
  have hint_inv : ∫ t in (1 : ℝ)..N, t⁻¹ = Real.log N := by
    have h0 : (0 : ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN1]; intro h; linarith [h.1]
    rw [integral_inv h0, div_one]
  have hint_sq : ∫ t in (1 : ℝ)..N, (1 : ℝ) / t ^ 2 = 1 - N⁻¹ := by
    have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) N, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((1 : ℝ) / t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le hN1] at ht
      convert (hasDerivAt_inv (zero_lt_one.trans_le ht.1).ne').neg using 1
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsq_int
    rw [hftc]; ring
  have hint_err : |∫ t in (1 : ℝ)..N,
        (resonatorSmoothSum t X / t ^ 2 - dickmanRho (Real.log t / Real.log X) / t)| ≤
      C₁ * B + 1 := by
    calc |∫ t in (1 : ℝ)..N,
            (resonatorSmoothSum t X / t ^ 2 - dickmanRho (Real.log t / Real.log X) / t)|
        ≤ ∫ t in (1 : ℝ)..N,
            |resonatorSmoothSum t X / t ^ 2 - dickmanRho (Real.log t / Real.log X) / t| :=
          intervalIntegral.abs_integral_le_integral_abs hN1
      _ ≤ ∫ t in (1 : ℝ)..N, ((C₁ / Real.log X) * t⁻¹ + (1 / t ^ 2)) := by
          refine intervalIntegral.integral_mono_on hN1 (hA_int.sub hrho_int).abs
            ((hinv_int.const_mul _).add hsq_int) fun t ht ↦ ?_
          have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
          have heq : resonatorSmoothSum t X / t ^ 2 - dickmanRho (Real.log t / Real.log X) / t =
              (resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)) / t ^ 2 := by
            field_simp [ht_pos.ne']
          rw [heq, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
          have hbound := div_le_div_of_nonneg_right (hC₁ X hX t ht.1) (sq_nonneg t)
          have hrhs : (C₁ * (t / Real.log X) + 1) / t ^ 2 = (C₁ / Real.log X) * t⁻¹ + 1 / t ^ 2 :=
            by field_simp [ht_pos.ne', hlogX_pos.ne']
          linarith
      _ = (C₁ / Real.log X) * Real.log N + (1 - N⁻¹) := by
          rw [intervalIntegral.integral_add (hinv_int.const_mul _) hsq_int,
            intervalIntegral.integral_const_mul, hint_inv, hint_sq]
      _ ≤ C₁ * B + 1 := by
          have hlogN : Real.log N ≤ B * Real.log X := by
            rw [← Real.log_rpow hX_pos]; exact Real.log_le_log hN_pos hNB
          have hmul : (C₁ / Real.log X) * Real.log N ≤ C₁ * B := by
            calc (C₁ / Real.log X) * Real.log N
                ≤ (C₁ / Real.log X) * (B * Real.log X) :=
                  mul_le_mul_of_nonneg_left hlogN (by positivity)
              _ = C₁ * B := by field_simp [hlogX_pos.ne']
          linarith [inv_pos.mpr hN_pos]
  have hsplit : resonatorDirichletSum X N -
        Real.log X * ∫ u in (0 : ℝ)..(Real.log N / Real.log X), dickmanRho u =
      resonatorSmoothSum N X / N +
        ∫ t in (1 : ℝ)..N,
          (resonatorSmoothSum t X / t ^ 2 - dickmanRho (Real.log t / Real.log X) / t) := by
    rw [resonatorDirichletSum_eq_div_add_integral hX0 hN1, ← integral_dickmanRho_log_div_eq hX1 hN1,
      intervalIntegral.integral_sub hA_int hrho_int]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private noncomputable def dickmanAux (u : ℝ) : ℝ :=
  1 - ∫ s in (1 : ℝ)..u, dickmanRho (s - 1) / s

private lemma dickmanAux_eq_dickmanRho {u : ℝ} (hu : 1 ≤ u) :
    dickmanAux u = dickmanRho u := by
  dsimp [dickmanAux]; exact (dickmanRho_eq_one_sub_integral hu).symm

private lemma hasDerivAt_dickmanAux {u : ℝ} (hu : 0 < u) :
    HasDerivAt dickmanAux (-dickmanRho (u - 1) / u) u := by
  have hint := intervalIntegrable_dickmanRho_sub_one_div zero_lt_one hu
  have hcont : ContinuousAt (fun s : ℝ ↦ dickmanRho (s - 1) / s) u :=
    continuousOn_dickmanRho_sub_one_div.continuousAt (Ioi_mem_nhds hu)
  have hsm : StronglyMeasurableAtFilter (fun s : ℝ ↦ dickmanRho (s - 1) / s) (𝓝 u) volume :=
    continuousOn_dickmanRho_sub_one_div.stronglyMeasurableAtFilter isOpen_Ioi u hu
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hint hsm hcont).const_sub 1
  change HasDerivAt (fun x : ℝ ↦ 1 - ∫ s in (1 : ℝ)..x, dickmanRho (s - 1) / s)
    (-dickmanRho (u - 1) / u) u
  simpa [neg_div] using hderiv

private lemma integral_rpow_neg_eq {σ a b : ℝ} (hσ1 : σ < 1) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ (-σ) = (b ^ (1 - σ) - a ^ (1 - σ)) / (1 - σ) := by
  have h1σ_ne : 1 - σ ≠ 0 := (sub_pos.mpr hσ1).ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-σ)) volume a b :=
    intervalIntegrable_rpow_on_Icc ha hab
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ x ^ (1 - σ) / (1 - σ)) (t ^ (-σ)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    refine ((Real.hasDerivAt_rpow_const (p := 1 - σ)
      (Or.inl (ha.trans_le ht.1).ne')).div_const (1 - σ)).congr_deriv ?_
    rw [show 1 - σ - 1 = -σ by ring, mul_div_cancel_left₀ _ h1σ_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma abs_main_sigma_integral_sub_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {X N : ℝ}
    (hX : 2 ≤ X) (hN : 1 ≤ N) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) volume 1 N ∧
      |N ^ (1 - σ) * dickmanRho (Real.log N / Real.log X) +
          σ * (∫ t in (1 : ℝ)..N, t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) -
          (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / Real.log X)| ≤
        (σ / (1 - σ) ^ 2) * (N ^ (1 - σ) / Real.log X) + σ / (1 - σ) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hint_main : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) volume 1 N := by
    refine (ContinuousOn.mul ?_ (continuous_dickmanRho.comp_continuousOn ?_)).intervalIntegrable
    · rw [Set.uIcc_of_le hN]
      exact continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc 1 N) ↦
        Or.inl (zero_lt_one.trans_le ht.1).ne'
    · rw [Set.uIcc_of_le hN]
      exact (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc 1 N) ↦
        (zero_lt_one.trans_le ht.1).ne').div_const _
  refine ⟨hint_main, ?_⟩
  rcases le_or_gt N X with hNX | hXN
  · have hrhoN : dickmanRho (Real.log N / Real.log X) = 1 := dickmanRho_of_le_one
      ((div_le_one hlogX_pos).mpr (Real.log_le_log (zero_lt_one.trans_le hN) hNX))
    have hint_eq : (∫ t in (1 : ℝ)..N, t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) =
        ∫ t in (1 : ℝ)..N, t ^ (-σ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hN] at ht
      have hrho_t : dickmanRho (Real.log t / Real.log X) = 1 := dickmanRho_of_le_one
        ((div_le_one hlogX_pos).mpr (Real.log_le_log (zero_lt_one.trans_le ht.1) (ht.2.trans hNX)))
      rw [hrho_t, mul_one]
    rw [hint_eq, integral_rpow_neg_eq hσ1 zero_lt_one hN, hrhoN, Real.one_rpow]
    have halg : N ^ (1 - σ) * 1 + σ * ((N ^ (1 - σ) - 1) / (1 - σ)) - N ^ (1 - σ) / (1 - σ) * 1 =
        -(σ / (1 - σ)) := by field_simp [h1σ.ne']; ring
    rw [halg, abs_neg, abs_of_nonneg (div_nonneg hσ0.le h1σ.le)]
    have hnn : 0 ≤ (σ / (1 - σ) ^ 2) * (N ^ (1 - σ) / Real.log X) := by positivity
    linarith
  · have hX1 : 1 ≤ X := by linarith
    have hint_1X : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) volume 1 X :=
      hint_main.mono_set (by
        rw [Set.uIcc_of_le hN, Set.uIcc_of_le hX1]; exact Set.Icc_subset_Icc_right hXN.le)
    have hint_XN : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) volume X N :=
      hint_main.mono_set (by
        rw [Set.uIcc_of_le hN, Set.uIcc_of_le hXN.le]; exact Set.Icc_subset_Icc_left hX1)
    have hint_1X_val : (∫ t in (1 : ℝ)..X, t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) =
        (X ^ (1 - σ) - 1) / (1 - σ) := by
      have hcongr : (∫ t in (1 : ℝ)..X, t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) =
          ∫ t in (1 : ℝ)..X, t ^ (-σ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hX1] at ht
        rw [dickmanRho_of_le_one ((div_le_one hlogX_pos).mpr
          (Real.log_le_log (zero_lt_one.trans_le ht.1) ht.2)), mul_one]
      rw [hcongr, integral_rpow_neg_eq hσ1 zero_lt_one hX1, Real.one_rpow]
    let H : ℝ → ℝ := fun t ↦ (t ^ (1 - σ) / (1 - σ)) * dickmanAux (Real.log t / Real.log X)
    let rem : ℝ → ℝ := fun t ↦
      (t ^ (-σ) / ((1 - σ) * Real.log t)) * dickmanRho (Real.log t / Real.log X - 1)
    let H' : ℝ → ℝ := fun t ↦ t ^ (-σ) * dickmanRho (Real.log t / Real.log X) - rem t
    have hrem_int : IntervalIntegrable rem volume X N := by
      refine (ContinuousOn.mul (ContinuousOn.div ?_ ?_ fun t ht ↦ ?_)
        (continuous_dickmanRho.comp_continuousOn ?_)).intervalIntegrable_of_Icc hXN.le
      · exact continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc X N) ↦
          Or.inl (hX_pos.trans_le ht.1).ne'
      · exact continuousOn_const.mul (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc X N) ↦
          (hX_pos.trans_le ht.1).ne')
      · exact mul_ne_zero h1σ.ne' (Real.log_pos (by linarith [ht.1])).ne'
      · exact ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc X N) ↦
          (hX_pos.trans_le ht.1).ne').div_const _).sub continuousOn_const
    have hH'_deriv : ∀ t ∈ Set.uIcc X N, HasDerivAt H (H' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hXN.le] at ht
      have ht_pos : 0 < t := hX_pos.trans_le ht.1
      set u : ℝ := Real.log t / Real.log X
      have hu1 : 1 ≤ u := (one_le_div hlogX_pos).mpr (Real.log_le_log hX_pos ht.1)
      have hu_pos : 0 < u := zero_lt_one.trans_le hu1
      have hf1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 - σ) / (1 - σ)) (t ^ (-σ)) t := by
        refine ((Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl ht_pos.ne')).div_const
          (1 - σ)).congr_deriv ?_
        rw [show 1 - σ - 1 = -σ by ring, mul_div_cancel_left₀ _ h1σ.ne']
      have hf2 : HasDerivAt (fun x : ℝ ↦ dickmanAux (Real.log x / Real.log X))
          ((-dickmanRho (u - 1) / u) * (t⁻¹ / Real.log X)) t := by
        convert (hasDerivAt_dickmanAux hu_pos).comp t
          ((Real.hasDerivAt_log ht_pos.ne').div_const (Real.log X)) using 1
        rfl
      refine (hf1.mul hf2).congr_deriv ?_
      have hrpow_mul : t ^ (1 - σ) * t⁻¹ = t ^ (-σ) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; congr 1; ring
      have hu_mul : u * Real.log X = Real.log t := div_mul_cancel₀ _ hlogX_pos.ne'
      dsimp [H', rem]; rw [dickmanAux_eq_dickmanRho hu1]
      calc t ^ (-σ) * dickmanRho u +
            (t ^ (1 - σ) / (1 - σ)) * ((-dickmanRho (u - 1) / u) * (t⁻¹ / Real.log X))
          = t ^ (-σ) * dickmanRho u -
              ((t ^ (1 - σ) * t⁻¹) / ((1 - σ) * (u * Real.log X))) * dickmanRho (u - 1) := by
            field_simp [h1σ.ne', hu_pos.ne', ht_pos.ne', hlogX_pos.ne']; ring
        _ = t ^ (-σ) * dickmanRho u - (t ^ (-σ) / ((1 - σ) * Real.log t)) * dickmanRho (u - 1) :=
            by rw [hrpow_mul, hu_mul]
    have hH_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH'_deriv (hint_XN.sub hrem_int)
    have hHN : H N = (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / Real.log X) := by
      have huN : 1 ≤ Real.log N / Real.log X :=
        (one_le_div hlogX_pos).mpr (Real.log_le_log hX_pos hXN.le)
      dsimp [H]; rw [dickmanAux_eq_dickmanRho huN]
    have hHX : H X = X ^ (1 - σ) / (1 - σ) := by
      dsimp [H]
      rw [div_self hlogX_pos.ne', dickmanAux_eq_dickmanRho le_rfl, dickmanRho_one, mul_one]
    have hXN_eq : (∫ t in X..N, t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) =
        (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / Real.log X) - X ^ (1 - σ) / (1 - σ) +
          ∫ t in X..N, rem t := by
      linarith [hH_ftc, hHN, hHX, intervalIntegral.integral_sub hint_XN hrem_int]
    have hrem_nn : 0 ≤ ∫ t in X..N, rem t :=
      intervalIntegral.integral_nonneg hXN.le fun t ht ↦
        mul_nonneg (div_nonneg (Real.rpow_nonneg (hX_pos.trans_le ht.1).le _)
          (mul_nonneg h1σ.le (Real.log_pos (by linarith [ht.1])).le)) (dickmanRho_nonneg _)
    have hrem_ub : ∫ t in X..N, rem t ≤ N ^ (1 - σ) / ((1 - σ) ^ 2 * Real.log X) := by
      have hbd := (intervalIntegrable_rpow_on_Icc (p := -σ) hX_pos hXN.le).const_mul
        (1 / ((1 - σ) * Real.log X))
      calc ∫ t in X..N, rem t
          ≤ ∫ t in X..N, (1 / ((1 - σ) * Real.log X)) * t ^ (-σ) := by
            refine intervalIntegral.integral_mono_on hXN.le hrem_int hbd fun t ht ↦ ?_
            have hinv_le : (1 / ((1 - σ) * Real.log t)) ≤ 1 / ((1 - σ) * Real.log X) :=
              one_div_le_one_div_of_le (mul_pos h1σ hlogX_pos)
                (mul_le_mul_of_nonneg_left (Real.log_le_log hX_pos ht.1) h1σ.le)
            have hrpow_nn : 0 ≤ t ^ (-σ) := Real.rpow_nonneg (hX_pos.trans_le ht.1).le _
            calc rem t ≤ (t ^ (-σ) / ((1 - σ) * Real.log t)) * 1 :=
                  mul_le_mul_of_nonneg_left (dickmanRho_le_one _)
                    (div_nonneg hrpow_nn (mul_nonneg h1σ.le (Real.log_pos (by linarith [ht.1])).le))
              _ = (1 / ((1 - σ) * Real.log t)) * t ^ (-σ) := by ring
              _ ≤ (1 / ((1 - σ) * Real.log X)) * t ^ (-σ) :=
                  mul_le_mul_of_nonneg_right hinv_le hrpow_nn
        _ = (1 / ((1 - σ) * Real.log X)) * ((N ^ (1 - σ) - X ^ (1 - σ)) / (1 - σ)) := by
            rw [intervalIntegral.integral_const_mul, integral_rpow_neg_eq hσ1 hX_pos hXN.le]
        _ ≤ (1 / ((1 - σ) * Real.log X)) * (N ^ (1 - σ) / (1 - σ)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ h1σ.le) (by positivity)
            linarith [Real.rpow_nonneg hX_pos.le (1 - σ)]
        _ = N ^ (1 - σ) / ((1 - σ) ^ 2 * Real.log X) := by
            field_simp [h1σ.ne', hlogX_pos.ne']
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_1X hint_XN
    have hdiff_eq : N ^ (1 - σ) * dickmanRho (Real.log N / Real.log X) +
          σ * (∫ t in (1 : ℝ)..N, t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) -
          (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / Real.log X) =
        σ * (∫ t in X..N, rem t) - σ / (1 - σ) := by
      rw [← hadj, hint_1X_val, hXN_eq]
      field_simp [h1σ.ne']; ring
    rw [hdiff_eq]
    calc |σ * (∫ t in X..N, rem t) - σ / (1 - σ)|
        ≤ |σ * (∫ t in X..N, rem t)| + |σ / (1 - σ)| := abs_sub _ _
      _ = σ * (∫ t in X..N, rem t) + σ / (1 - σ) := by
          rw [abs_of_nonneg (mul_nonneg hσ0.le hrem_nn), abs_of_nonneg (div_nonneg hσ0.le h1σ.le)]
      _ ≤ σ * (N ^ (1 - σ) / ((1 - σ) ^ 2 * Real.log X)) + σ / (1 - σ) := by gcongr
      _ = (σ / (1 - σ) ^ 2) * (N ^ (1 - σ) / Real.log X) + σ / (1 - σ) := by
          field_simp [h1σ.ne', hlogX_pos.ne']

/-- Uniform Dickman evaluation of the $\sigma$-line resonator Dirichlet partial sum
$D_N(\sigma)$ for $0 < \sigma < 1$: there exists $C > 0$ depending only on $\sigma$ such that
for all $X \ge 2$ and $N \ge 1$,
$\bigl\lvert D_N(\sigma) - \frac{N^{1 - \sigma}}{1 - \sigma} \rho(\log N / \log X) \bigr\rvert
  \le C \bigl(\frac{N^{1 - \sigma}}{\log X} + 1\bigr)$. -/
theorem exists_abs_resonatorDirichletSumSigma_sub_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ X ≥ (2 : ℝ), ∀ N : ℝ, 1 ≤ N →
      |resonatorDirichletSumSigma X σ N -
          (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / Real.log X)| ≤
        C * (N ^ (1 - σ) / Real.log X + 1) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_resonatorSmoothSum_sub_mul_dickmanRho_le
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  let K₁ : ℝ := C₁ + σ * C₁ / (1 - σ) + σ / (1 - σ) ^ 2
  let K₂ : ℝ := 2 + σ / (1 - σ)
  refine ⟨max K₁ K₂, lt_of_lt_of_le (by positivity) (le_max_right K₁ K₂),
    fun X hX N hN1 ↦ ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hN_pos : 0 < N := zero_lt_one.trans_le hN1
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  obtain ⟨hint_main, hmain_err⟩ := abs_main_sigma_integral_sub_le hσ0 hσ1 hX hN1
  have hint_A := intervalIntegrable_resonatorSmoothSum_mul_rpow (p := -σ - 1) hX0 hN1
  have hmain_eq_on : ∀ t ∈ Set.Icc (1 : ℝ) N,
      t ^ (-σ) * dickmanRho (Real.log t / Real.log X) =
        (t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1) := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    calc t ^ (-σ) * dickmanRho (Real.log t / Real.log X)
        = (t * t ^ (-σ - 1)) * dickmanRho (Real.log t / Real.log X) := by
          rw [← Real.rpow_one_add' ht_pos.le (by linarith : 1 + (-σ - 1) ≠ 0)]
          congr 2; ring
      _ = (t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1) := by ring
  have hint_main' : IntervalIntegrable
      (fun t : ℝ ↦ (t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1)) volume 1 N := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hN1] at hint_main ⊢
    exact hint_main.congr_fun (fun t ht ↦ hmain_eq_on t ⟨ht.1.le, ht.2⟩) measurableSet_Ioc
  have hNrpow_mul : N * N ^ (-σ) = N ^ (1 - σ) := by
    rw [← Real.rpow_one_add' hN_pos.le (by linarith : 1 + -σ ≠ 0), show 1 + -σ = 1 - σ by ring]
  have hbd_err : |(resonatorSmoothSum N X - N * dickmanRho (Real.log N / Real.log X)) * N ^ (-σ)| ≤
      C₁ * (N ^ (1 - σ) / Real.log X) + 1 := by
    have hNrpow_nn : 0 ≤ N ^ (-σ) := Real.rpow_nonneg hN_pos.le (-σ)
    have hNrpow_le1 : N ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    rw [abs_mul, abs_of_nonneg hNrpow_nn]
    calc |resonatorSmoothSum N X - N * dickmanRho (Real.log N / Real.log X)| * N ^ (-σ)
        ≤ (C₁ * (N / Real.log X) + 1) * N ^ (-σ) :=
          mul_le_mul_of_nonneg_right (hC₁ X hX N hN1) hNrpow_nn
      _ = C₁ * ((N * N ^ (-σ)) / Real.log X) + N ^ (-σ) := by ring
      _ ≤ C₁ * (N ^ (1 - σ) / Real.log X) + 1 := by rw [hNrpow_mul]; linarith
  have heq_diff : (fun t : ℝ ↦
        resonatorSmoothSum t X * t ^ (-σ - 1) -
          (t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1)) =
      fun t : ℝ ↦
        (resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1) :=
    funext fun _ ↦ (sub_mul _ _ _).symm
  have hint_diff : IntervalIntegrable
      (fun t : ℝ ↦
        (resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1))
      volume 1 N := heq_diff ▸ (hint_A.sub hint_main')
  have hint_err : |σ * ∫ t in (1 : ℝ)..N,
        (resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1)| ≤
      (σ * C₁ / (1 - σ)) * (N ^ (1 - σ) / Real.log X) + 1 := by
    rw [abs_mul, abs_of_pos hσ0]
    have hbd1 := (intervalIntegrable_rpow_on_Icc (p := -σ) zero_lt_one hN1).const_mul
      (C₁ / Real.log X)
    have hbd2 := intervalIntegrable_rpow_on_Icc (p := -σ - 1) zero_lt_one hN1
    have hle : |∫ t in (1 : ℝ)..N,
          (resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1)| ≤
        ∫ t in (1 : ℝ)..N,
          |(resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1)| :=
      intervalIntegral.abs_integral_le_integral_abs hN1
    have hmono : (∫ t in (1 : ℝ)..N,
          |(resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1)|) ≤
        ∫ t in (1 : ℝ)..N, ((C₁ / Real.log X) * t ^ (-σ) + t ^ (-σ - 1)) := by
      refine intervalIntegral.integral_mono_on hN1 hint_diff.abs (hbd1.add hbd2) fun t ht ↦ ?_
      have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
      have htrpow_nn : 0 ≤ t ^ (-σ - 1) := Real.rpow_nonneg ht_pos.le _
      have htmul : t * t ^ (-σ - 1) = t ^ (-σ) := by
        rw [← Real.rpow_one_add' ht_pos.le (by linarith : 1 + (-σ - 1) ≠ 0)]; congr 1; ring
      rw [abs_mul, abs_of_nonneg htrpow_nn]
      calc |resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)| * t ^ (-σ - 1)
          ≤ (C₁ * (t / Real.log X) + 1) * t ^ (-σ - 1) :=
            mul_le_mul_of_nonneg_right (hC₁ X hX t ht.1) htrpow_nn
        _ = (C₁ / Real.log X) * t ^ (-σ) + t ^ (-σ - 1) := by rw [← htmul]; ring
    have hint_bd_val : (∫ t in (1 : ℝ)..N, ((C₁ / Real.log X) * t ^ (-σ) + t ^ (-σ - 1))) =
        (C₁ / Real.log X) * ((N ^ (1 - σ) - 1) / (1 - σ)) + (1 - N ^ (-σ)) / σ := by
      rw [intervalIntegral.integral_add hbd1 hbd2, intervalIntegral.integral_const_mul,
        integral_rpow_neg_eq hσ1 zero_lt_one hN1, Real.one_rpow,
        integral_rpow_neg_sub_one_eq hσ0.ne' zero_lt_one hN1, Real.one_rpow]
    have hcalc : σ * ((C₁ / Real.log X) * ((N ^ (1 - σ) - 1) / (1 - σ)) + (1 - N ^ (-σ)) / σ) ≤
        (σ * C₁ / (1 - σ)) * (N ^ (1 - σ) / Real.log X) + 1 := by
      have h1 : (N ^ (1 - σ) - 1) / (1 - σ) ≤ N ^ (1 - σ) / (1 - σ) :=
        div_le_div_of_nonneg_right (by linarith) h1σ.le
      have h2 : σ * ((1 - N ^ (-σ)) / σ) ≤ 1 := by
        rw [mul_div_cancel₀ _ hσ0.ne']; linarith [Real.rpow_nonneg hN_pos.le (-σ)]
      have h3 : σ * ((C₁ / Real.log X) * ((N ^ (1 - σ) - 1) / (1 - σ))) ≤
          (σ * C₁ / (1 - σ)) * (N ^ (1 - σ) / Real.log X) := by
        calc σ * ((C₁ / Real.log X) * ((N ^ (1 - σ) - 1) / (1 - σ)))
            ≤ σ * ((C₁ / Real.log X) * (N ^ (1 - σ) / (1 - σ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hσ0.le
          _ = (σ * C₁ / (1 - σ)) * (N ^ (1 - σ) / Real.log X) := by ring
      linarith [mul_add σ ((C₁ / Real.log X) * ((N ^ (1 - σ) - 1) / (1 - σ))) ((1 - N ^ (-σ)) / σ)]
    exact (mul_le_mul_of_nonneg_left (hle.trans (hmono.trans_eq hint_bd_val)) hσ0.le).trans hcalc
  have hmain_int_eq : (∫ t in (1 : ℝ)..N, t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) =
      ∫ t in (1 : ℝ)..N, (t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hN1] at ht; exact hmain_eq_on t ht
  have hdecomp : resonatorDirichletSumSigma X σ N -
        (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / Real.log X) =
      (resonatorSmoothSum N X - N * dickmanRho (Real.log N / Real.log X)) * N ^ (-σ) +
        σ * (∫ t in (1 : ℝ)..N,
          (resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1)) +
        (N ^ (1 - σ) * dickmanRho (Real.log N / Real.log X) +
          σ * (∫ t in (1 : ℝ)..N, t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) -
          (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / Real.log X)) := by
    rw [resonatorDirichletSumSigma_eq_mul_add_integral hX0 hσ0 hN1, hmain_int_eq, ← heq_diff,
      intervalIntegral.integral_sub hint_A hint_main', ← hNrpow_mul]
    ring
  rw [hdecomp]
  have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  have hsum : |((resonatorSmoothSum N X - N * dickmanRho (Real.log N / Real.log X)) * N ^ (-σ))| +
        |σ * ∫ t in (1 : ℝ)..N,
          (resonatorSmoothSum t X - t * dickmanRho (Real.log t / Real.log X)) * t ^ (-σ - 1)| +
        |N ^ (1 - σ) * dickmanRho (Real.log N / Real.log X) +
          σ * (∫ t in (1 : ℝ)..N, t ^ (-σ) * dickmanRho (Real.log t / Real.log X)) -
          (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / Real.log X)| ≤
      K₁ * (N ^ (1 - σ) / Real.log X) + K₂ := by
    dsimp [K₁, K₂]; linarith [hbd_err, hint_err, hmain_err]
  have hle_max : K₁ * (N ^ (1 - σ) / Real.log X) + K₂ ≤
      max K₁ K₂ * (N ^ (1 - σ) / Real.log X + 1) := by
    have hnn : 0 ≤ N ^ (1 - σ) / Real.log X :=
      div_nonneg (Real.rpow_nonneg hN_pos.le _) hlogX_pos.le
    rw [mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn) (le_max_right _ _)
  exact (htri _ _ _).trans (hsum.trans hle_max)

end Papers.arxiv_2609_18938
