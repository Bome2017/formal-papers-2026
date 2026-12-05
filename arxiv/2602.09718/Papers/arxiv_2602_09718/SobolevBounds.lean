module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "SAQNN: Spectral Adaptive Quantum Neural Network as a Universal Approximator",
   arXiv:2602.09718, https://arxiv.org/abs/2602.09718. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09718.Sobolev
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Sobolev Approximation Bounds and Theorem 2 (`arXiv:2602.09718`)

This module proves the repaired quantitative approximation-number bounds of Lemma `lem:error`
(`main.tex:1141-1152`) via an elementary self-contained Chernoff / Jacobi-theta lattice-point
argument on standard Lean axioms, and proves **Theorem 2** (`\label{thm2}`,
`main.tex:382-399, 1156-1316`) for compiled `{1-qubit, CNOT}` SAQNN circuits with explicit width,
layered depth, parameter count, and `n ≤ (d + 1 / ε)^{16 (1 / ε)^{2 / s}}` complexity bounds.

## Main definitions

* `jacobiTheta`: the 1D theta sum `∑' k : ℤ, exp(-t k^2)` used for lattice-point Chernoff bounds.

## Main results

* `lem_error_periodic_branch1`: Branch 1 of Lemma `lem:error` (`d ≥ 2`, `d ≤ n ≤ 2^d`) with the
  verbatim constant `4^s` on `PeriodicSobolev d s`.
* `lem_error_periodic_branch2`: Repaired Branch 2 of Lemma `lem:error` (`d ≥ 1`, `n ≥ 2^d`) with
  constant `6^s` on `PeriodicSobolev d s` (Counterexample B in `Sobolev.lean` rules out `4^s`).
* `lem_error_unitTorus_branch1`, `lem_error_unitTorus_branch2`: Both branches of Lemma `lem:error`
  with the verbatim constant `4^s` on `UnitTorusSobolev d s` (`[0, 1]^d` normalization).
* `theorem2_sobolev_saqnn_torus`, `theorem2_sobolev_saqnn`: **Theorem 2** for
  both normalized torus `L^2(𝕋^d)` and unnormalized `L^2([-\pi, \pi]^d)` Sobolev unit balls,
  realized by the compiled `2 * m`-qubit `{1-qubit, CNOT}` circuit `saqnnCompiledCircuit`.
-/

public section

namespace Papers.arxiv_2602_09718

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

/-! ### Elementary Jacobi-Theta Chernoff Bound on Lattice Balls -/

/-- The 1D Jacobi theta sum `θ(t) = ∑' k : ℤ, exp(-t k^2)`. -/
noncomputable def jacobiTheta (t : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-t * (k : ℝ) ^ 2)

private lemma summable_exp_neg_nat_sq {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ Real.exp (-t * (k : ℝ) ^ 2) := by
  have hgeom : Summable fun k : ℕ ↦ (Real.exp (-t)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hnat : k ≤ k ^ 2 := by nlinarith
    exact_mod_cast hnat
  nlinarith

private lemma summable_exp_neg_int_sq {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ ↦ Real.exp (-t * (k : ℝ) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_exp_neg_nat_sq ht
  · simpa using summable_exp_neg_nat_sq ht

private lemma jacobiTheta_eq_one_add_two_tsum {t : ℝ} (ht : 0 < t) :
    jacobiTheta t = 1 + 2 * ∑' k : ℕ, Real.exp (-t * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  unfold jacobiTheta
  have hs_nat : Summable fun k : ℕ ↦ Real.exp (-t * (k : ℝ) ^ 2) := summable_exp_neg_nat_sq ht
  have hs_neg : Summable fun k : ℕ ↦ Real.exp (-t * ((-(k + 1 : ℕ) : ℤ) : ℝ) ^ 2) := by
    have h1 : (fun k : ℕ ↦ Real.exp (-t * ((-(k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) =
        fun k : ℕ ↦ Real.exp (-t * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      funext k; push_cast; ring_nf
    rw [h1]
    exact (summable_nat_add_iff 1).mpr hs_nat
  rw [tsum_of_nat_of_neg_add_one (by simpa using hs_nat) (by simpa using hs_neg)]
  simp only [Int.cast_natCast]
  rw [hs_nat.tsum_eq_zero_add]
  have hneg_eq : (∑' n : ℕ, Real.exp (-t * ((-(n + 1 : ℤ) : ℤ) : ℝ) ^ 2)) =
      ∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    congr 1; funext n; push_cast; ring_nf
  rw [hneg_eq]
  simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
  ring

private lemma jacobiTheta_le_geom {t : ℝ} (ht : 0 < t) :
    jacobiTheta t ≤ 1 + 2 * Real.exp (-t) / (1 - Real.exp (-2 * t)) := by
  rw [jacobiTheta_eq_one_add_two_tsum ht]
  have hr_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun k : ℕ ↦ Real.exp (-t) * (Real.exp (-2 * t)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left _
  have hterm : ∀ k : ℕ, Real.exp (-t * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-t) * (Real.exp (-2 * t)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast
    nlinarith [sq_nonneg (k : ℝ)]
  have htsum : (∑' k : ℕ, Real.exp (-t * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
      Real.exp (-t) / (1 - Real.exp (-2 * t)) := by
    have h1 := ((summable_nat_add_iff 1).mpr (summable_exp_neg_nat_sq ht)).tsum_le_tsum hterm hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt, ← div_eq_mul_inv] at h1
    exact h1
  have hmul : 2 * (Real.exp (-t) / (1 - Real.exp (-2 * t))) =
      2 * Real.exp (-t) / (1 - Real.exp (-2 * t)) := by ring
  linarith

private lemma jacobiTheta_le_gaussian {t : ℝ} (ht : 0 < t) :
    jacobiTheta t ≤ 1 + Real.sqrt (Real.pi / t) := by
  rw [jacobiTheta_eq_one_add_two_tsum ht]
  have hint_all : Integrable (fun x : ℝ ↦ Real.exp (-t * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq ht
  have hrange : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, Real.exp (-t * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
        ∫ x in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-t * x ^ 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (N : ℝ)) (Set.Ioc (N : ℝ) ((N + 1 : ℕ) : ℝ)) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.2, hx2.1]
      have hunion : Set.Ioc (0 : ℝ) (N : ℝ) ∪ Set.Ioc (N : ℝ) ((N + 1 : ℕ) : ℝ) =
          Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ) :=
        Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg N) (by push_cast; linarith)
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hint_all.integrableOn
        hint_all.integrableOn]
      have hstep : Real.exp (-t * ((N + 1 : ℕ) : ℝ) ^ 2) ≤
          ∫ x in Set.Ioc (N : ℝ) ((N + 1 : ℕ) : ℝ), Real.exp (-t * x ^ 2) := by
        have hconst : Real.exp (-t * ((N + 1 : ℕ) : ℝ) ^ 2) =
            ∫ _x in Set.Ioc (N : ℝ) ((N + 1 : ℕ) : ℝ), Real.exp (-t * ((N + 1 : ℕ) : ℝ) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by push_cast; linarith)]
          push_cast; ring
        rw [hconst]
        refine setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
          hint_all.integrableOn measurableSet_Ioc fun x hx ↦ ?_
        apply Real.exp_le_exp.mpr
        have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg N) hx.1.le
        have hsq : x ^ 2 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [hx.2]
        nlinarith
      linarith
  have hle_Ioi : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, Real.exp (-t * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
        Real.sqrt (Real.pi / t) / 2 := by
    intro N
    refine (hrange N).trans ?_
    rw [← integral_gaussian_Ioi t]
    exact setIntegral_mono_set hint_all.integrableOn
      (Filter.Eventually.of_forall fun x ↦ Real.exp_nonneg _)
      (Filter.Eventually.of_forall fun _ hx ↦ hx.1)
  have hs : Summable fun k : ℕ ↦ Real.exp (-t * ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (summable_exp_neg_nat_sq ht)
  have htsum : (∑' k : ℕ, Real.exp (-t * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤
      Real.sqrt (Real.pi / t) / 2 :=
    le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hle_Ioi)
  linarith

private lemma cumCard_ceil_le_chernoff {d : ℕ} {R t : ℝ} (ht : 0 < t) :
    (cumCard d (Nat.ceil R) : ℝ) ≤ Real.exp (t * R) * (jacobiTheta t) ^ d := by
  rw [cumCard_eq_card_ball]
  let B := (cubeFreqs d (Nat.ceil R)).filter fun j ↦ freqNormSq d j < Nat.ceil R
  have h1 : (B.card : ℝ) ≤
      Real.exp (t * R) * ∑ j ∈ B, Real.exp (-t * (freqNormSq d j : ℝ)) := by
    rw [Finset.mul_sum]
    have hcard_eq : (B.card : ℝ) = ∑ _j ∈ B, (1 : ℝ) := by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hlt_ceil : freqNormSq d j < Nat.ceil R := (Finset.mem_filter.mp hj).2
    have hlt_R : (freqNormSq d j : ℝ) < R := Nat.lt_ceil.mp hlt_ceil
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  have h2 : (∑ j ∈ B, Real.exp (-t * (freqNormSq d j : ℝ))) ≤
      ∑ j ∈ cubeFreqs d (Nat.ceil R), Real.exp (-t * (freqNormSq d j : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Real.exp_nonneg _
  have h3 : (∑ j ∈ cubeFreqs d (Nat.ceil R), Real.exp (-t * (freqNormSq d j : ℝ))) =
      (∑ k ∈ Finset.Icc (-(Nat.ceil R : ℤ)) (Nat.ceil R : ℤ),
        Real.exp (-t * (k : ℝ) ^ 2)) ^ d := by
    have hprod : ∀ j : Fin d → ℤ,
        Real.exp (-t * (freqNormSq d j : ℝ)) = ∏ l : Fin d, Real.exp (-t * (j l : ℝ) ^ 2) := by
      intro j
      rw [freqNormSq_cast_real, Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    have hcube : cubeFreqs d (Nat.ceil R) =
        Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(Nat.ceil R : ℤ)) (Nat.ceil R : ℤ)) := by
      ext j; simp [mem_cubeFreqs_iff, Fintype.mem_piFinset]
    rw [hcube]
    have hpu := Finset.prod_univ_sum
      (t := fun _ : Fin d ↦ Finset.Icc (-(Nat.ceil R : ℤ)) (Nat.ceil R : ℤ))
      (f := fun _ k ↦ Real.exp (-t * (k : ℝ) ^ 2))
    rw [← hpu]
    simp
  have h4 : (∑ k ∈ Finset.Icc (-(Nat.ceil R : ℤ)) (Nat.ceil R : ℤ),
      Real.exp (-t * (k : ℝ) ^ 2)) ≤ jacobiTheta t :=
    (summable_exp_neg_int_sq ht).sum_le_tsum _ fun _ _ ↦ Real.exp_nonneg _
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc (-(Nat.ceil R : ℤ)) (Nat.ceil R : ℤ),
      Real.exp (-t * (k : ℝ) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  calc (B.card : ℝ)
      ≤ Real.exp (t * R) * ∑ j ∈ B, Real.exp (-t * (freqNormSq d j : ℝ)) := h1
    _ ≤ Real.exp (t * R) *
          ∑ j ∈ cubeFreqs d (Nat.ceil R), Real.exp (-t * (freqNormSq d j : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    _ = Real.exp (t * R) *
          (∑ k ∈ Finset.Icc (-(Nat.ceil R : ℤ)) (Nat.ceil R : ℤ),
            Real.exp (-t * (k : ℝ) ^ 2)) ^ d := by rw [h3]
    _ ≤ Real.exp (t * R) * (jacobiTheta t) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nonneg h4 d) (Real.exp_nonneg _)

/-! ### Repaired Lemma `lem:error` (`main.tex:1141-1152`) -/

private lemma lem_error_branch1_cumCard {d n : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) (hn2d : n ≤ 2 ^ d) :
    let L : ℝ := Real.logb 2 n
    let R : ℝ := L / (16 * Real.logb 2 (1 + (d : ℝ) / L))
    cumCard d (Nat.ceil R) ≤ n ∧ 0 < R := by
  intro L R
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hn_ge_d : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := hd_ge2.trans hn_ge_d
  have hn_le_2d : (n : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hn2d
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L, Real.logb]
    rw [one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hn_ge2
  have hL_le_d : L ≤ (d : ℝ) := by
    dsimp only [L, Real.logb]
    rw [div_le_iff₀ hlog2_pos]
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ d) := Real.log_le_log (by positivity) hn_le_2d
      _ = (d : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let A : ℝ := 1 + (d : ℝ) / L
  have hA_ge2 : 2 ≤ A := by
    have h1 : 1 ≤ (d : ℝ) / L := (one_le_div hL_pos).mpr hL_le_d
    dsimp only [A]; linarith
  have hA_pos : 0 < A := by linarith
  have hlogA_ge : Real.log 2 ≤ Real.log A := Real.log_le_log (by norm_num) hA_ge2
  have hlogA_pos : 0 < Real.log A := lt_of_lt_of_le hlog2_pos hlogA_ge
  have hlog2A_pos : 0 < Real.logb 2 A := div_pos hlogA_pos hlog2_pos
  have hR_pos : 0 < R := div_pos hL_pos (by positivity)
  let t : ℝ := Real.log (8 * A)
  have h8A_ge16 : 16 ≤ 8 * A := by linarith
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have hexp_neg_t : Real.exp (-t) = (8 * A)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hexp_neg_t_le : Real.exp (-t) ≤ 1 / 16 := by
    rw [hexp_neg_t, one_div]
    exact inv_anti₀ (by norm_num) h8A_ge16
  have hexp_neg_2t : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hdenom_ge : 2 / 3 ≤ 1 - Real.exp (-2 * t) := by
    rw [hexp_neg_2t]
    have hsq : (Real.exp (-t)) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hexp_neg_t_le 2
    linarith
  have htheta_le : jacobiTheta t ≤ Real.exp (3 * L / (8 * (d : ℝ))) := by
    have h1 := jacobiTheta_le_geom ht_pos
    have h2 : 2 * Real.exp (-t) / (1 - Real.exp (-2 * t)) ≤ 3 * Real.exp (-t) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.exp_nonneg (-t)]
    have h3 : 3 * Real.exp (-t) ≤ 3 * L / (8 * (d : ℝ)) := by
      rw [hexp_neg_t]
      have hAdL : (d : ℝ) / L ≤ A := by dsimp only [A]; linarith
      have hinv : A⁻¹ ≤ L / (d : ℝ) := by
        have h := inv_anti₀ (div_pos (by positivity) hL_pos) hAdL
        simpa [inv_div] using h
      calc 3 * (8 * A)⁻¹ = 3 / 8 * A⁻¹ := by rw [mul_inv]; ring
        _ ≤ 3 / 8 * (L / (d : ℝ)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = 3 * L / (8 * (d : ℝ)) := by ring
    calc jacobiTheta t ≤ 1 + 3 * L / (8 * (d : ℝ)) := by linarith
      _ ≤ Real.exp (3 * L / (8 * (d : ℝ))) := by
        linarith [Real.add_one_le_exp (3 * L / (8 * (d : ℝ)))]
  have htheta_pow : (jacobiTheta t) ^ d ≤ Real.exp (3 / 8 * L) := by
    have h0 : 0 ≤ jacobiTheta t := tsum_nonneg fun _ ↦ Real.exp_nonneg _
    calc (jacobiTheta t) ^ d
        ≤ (Real.exp (3 * L / (8 * (d : ℝ)))) ^ d := pow_le_pow_left₀ h0 htheta_le d
      _ = Real.exp ((d : ℝ) * (3 * L / (8 * (d : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (3 / 8 * L) := by congr 1; field_simp [(by positivity : (d : ℝ) ≠ 0)]
  have ht_le : t ≤ 4 * Real.log A := by
    dsimp only [t]
    rw [Real.log_mul (by norm_num) hA_pos.ne']
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have htR_le : t * R ≤ Real.log 2 / 4 * L := by
    have hR_eq : R = L * Real.log 2 / (16 * Real.log A) := by
      change L / (16 * (Real.log A / Real.log 2)) = L * Real.log 2 / (16 * Real.log A)
      field_simp [hlog2_pos.ne', hlogA_pos.ne']
    calc t * R ≤ (4 * Real.log A) * R := mul_le_mul_of_nonneg_right ht_le hR_pos.le
      _ = Real.log 2 / 4 * L := by rw [hR_eq]; field_simp [hlogA_pos.ne']; ring
  have hcher : (cumCard d (Nat.ceil R) : ℝ) ≤ (n : ℝ) := by
    calc (cumCard d (Nat.ceil R) : ℝ)
        ≤ Real.exp (t * R) * (jacobiTheta t) ^ d := cumCard_ceil_le_chernoff ht_pos
      _ ≤ Real.exp (Real.log 2 / 4 * L) * Real.exp (3 / 8 * L) :=
          mul_le_mul (Real.exp_le_exp.mpr htR_le) htheta_pow (pow_nonneg (tsum_nonneg fun _ ↦
            Real.exp_nonneg _) d) (Real.exp_nonneg _)
      _ = Real.exp ((Real.log 2 / 4 + 3 / 8) * L) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.log 2 * L) := by
          apply Real.exp_le_exp.mpr
          have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
          nlinarith
      _ = (n : ℝ) := by
          dsimp only [L, Real.logb]
          rw [mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log (by positivity)]
  exact ⟨by exact_mod_cast hcher, hR_pos⟩

/-- **Repaired Lemma `lem:error`, Branch 1 (`main.tex:1147`)**:
For `d ≥ 2`, `d ≤ n ≤ 2^d`, and `s > 0`, the `n`-th approximation number of
`id : PeriodicSobolev d s → L²(𝕋^d)` satisfies the verbatim `4^s` bound
`a_n ≤ 4^s (log₂(1 + d / log₂ n) / log₂ n)^{s/2}`. -/
theorem lem_error_periodic_branch1 {d n : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) (hn2d : n ≤ 2 ^ d)
    {s : ℝ} (hs : 0 < s) :
    (approxNumber (periodicSobolevEmbedding d (by omega) hs.le) n : ℝ) ≤
      (4 : ℝ) ^ s *
        (Real.logb 2 (1 + (d : ℝ) / Real.logb 2 n) / Real.logb 2 n) ^ (s / 2) := by
  let L : ℝ := Real.logb 2 n
  let R : ℝ := L / (16 * Real.logb 2 (1 + (d : ℝ) / L))
  rcases lem_error_branch1_cumCard hd2 hdn hn2d with ⟨hcard, hR_pos⟩
  have h1 := approxNumber_periodicSobolev_le_of_cumCard_le (by omega) hs.le hcard
  refine h1.trans ?_
  have hceil : R ≤ (1 + (Nat.ceil R : ℝ)) := by linarith [Nat.le_ceil R]
  have h2 : (1 + (Nat.ceil R : ℝ)) ^ (-s / 2) ≤ R ^ (-s / 2) :=
    Real.rpow_le_rpow_of_nonpos hR_pos hceil (by linarith)
  refine h2.trans_eq ?_
  have hR_inv : R ^ (-s / 2) = (R⁻¹) ^ (s / 2) := by
    rw [Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le]
    congr 1; ring
  rw [hR_inv]
  have hinv_eq : R⁻¹ = (16 : ℝ) * (Real.logb 2 (1 + (d : ℝ) / L) / L) := by
    dsimp only [R]; field_simp
  rw [hinv_eq, Real.mul_rpow (by norm_num) (by
    have h16 : (0 : ℝ) < 16 := by norm_num
    have := inv_pos.mpr hR_pos
    rw [hinv_eq] at this
    nlinarith)]
  congr 1
  have h16_eq : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h16_eq, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private lemma exp_half_le_165 : Real.exp (1 / 2 : ℝ) ≤ 1.65 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]

private lemma exp_neg_le_of_cubic {t b : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (hcubic : b ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6) : Real.exp (-t) ≤ b⁻¹ := by
  rw [Real.exp_neg]
  apply inv_anti₀ hb
  have hsum := Real.sum_le_exp_of_nonneg ht 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, div_one, pow_one, zero_add] at hsum
  norm_num at hsum
  linarith

private lemma exp_half_mul_theta_le_of_interval {m lo hi b : ℝ}
    (hlo : lo ≤ m) (hhi : m ≤ hi) (hlo_pos : 0 < lo) (hb : 1 < b)
    (hcubic : b ≤ 1 + (18 / hi ^ 2) + (18 / hi ^ 2) ^ 2 / 2 + (18 / hi ^ 2) ^ 3 / 6)
    (hnum : 1.65 * (1 + 2 * b⁻¹ / (1 - (b⁻¹) ^ 2)) ≤ lo) :
    Real.exp (1 / 2 : ℝ) * jacobiTheta (18 / m ^ 2) ≤ m := by
  have hm_pos : 0 < m := lt_of_lt_of_le hlo_pos hlo
  have hhi_pos : 0 < hi := lt_of_lt_of_le hm_pos hhi
  have ht_pos : 0 < 18 / m ^ 2 := by positivity
  have ht_ge : 18 / hi ^ 2 ≤ 18 / m ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hm_pos 2)
      (pow_le_pow_left₀ hm_pos.le hhi 2)
  have hexp_le : Real.exp (-(18 / m ^ 2)) ≤ b⁻¹ := by
    have h1 : Real.exp (-(18 / m ^ 2)) ≤ Real.exp (-(18 / hi ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact h1.trans (exp_neg_le_of_cubic (by positivity) (by linarith) hcubic)
  have hbinv_lt1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hexp2_le : Real.exp (-2 * (18 / m ^ 2)) ≤ (b⁻¹) ^ 2 := by
    have hsq : Real.exp (-2 * (18 / m ^ 2)) = (Real.exp (-(18 / m ^ 2))) ^ 2 := by
      conv_rhs => rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [hsq]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le 2
  have hdenom_pos : 0 < 1 - (b⁻¹) ^ 2 := by nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ b)]
  have htheta_le : jacobiTheta (18 / m ^ 2) ≤ 1 + 2 * b⁻¹ / (1 - (b⁻¹) ^ 2) := by
    refine (jacobiTheta_le_geom ht_pos).trans ?_
    have hdiv : 2 * Real.exp (-(18 / m ^ 2)) / (1 - Real.exp (-2 * (18 / m ^ 2))) ≤
        2 * b⁻¹ / (1 - (b⁻¹) ^ 2) :=
      div_le_div₀ (by positivity) (by linarith) hdenom_pos (by linarith)
    linarith
  have htheta_nonneg : 0 ≤ jacobiTheta (18 / m ^ 2) := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  calc Real.exp (1 / 2 : ℝ) * jacobiTheta (18 / m ^ 2)
      ≤ 1.65 * (1 + 2 * b⁻¹ / (1 - (b⁻¹) ^ 2)) :=
        mul_le_mul exp_half_le_165 htheta_le htheta_nonneg (by norm_num)
    _ ≤ lo := hnum
    _ ≤ m := hlo

private lemma exp_half_mul_theta_le {m : ℝ} (hm : 2 ≤ m) :
    Real.exp (1 / 2 : ℝ) * jacobiTheta (18 / m ^ 2) ≤ m := by
  by_cases h1 : m ≤ 2.5
  · exact exp_half_mul_theta_le_of_interval hm h1 (by norm_num) (b := 12) (by norm_num)
      (by norm_num) (by norm_num)
  · push Not at h1
    by_cases h2 : m ≤ 3.4
    · exact exp_half_mul_theta_le_of_interval h1.le h2 (by norm_num) (b := 4.3) (by norm_num)
        (by norm_num) (by norm_num)
    · push Not at h2
      by_cases h3 : m ≤ 4.4
      · exact exp_half_mul_theta_le_of_interval h2.le h3 (by norm_num) (b := 2.49) (by norm_num)
          (by norm_num) (by norm_num)
      · push Not at h3
        by_cases h4 : m ≤ 5.5
        · exact exp_half_mul_theta_le_of_interval h3.le h4 (by norm_num) (b := 1.8) (by norm_num)
            (by norm_num) (by norm_num)
        · push Not at h4
          have hm_pos : 0 < m := by linarith
          have ht_pos : 0 < 18 / m ^ 2 := by positivity
          have hgauss := jacobiTheta_le_gaussian ht_pos
          have hsqrt_eq : Real.sqrt (Real.pi / (18 / m ^ 2)) = m * Real.sqrt (Real.pi / 18) := by
            have h1 : Real.pi / (18 / m ^ 2) = m ^ 2 * (Real.pi / 18) := by
              field_simp
            rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hm_pos.le]
          rw [hsqrt_eq] at hgauss
          have hsqrt_lt : 1.65 * Real.sqrt (Real.pi / 18) ≤ 0.7 := by
            have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
            have hsq : (1.65 * Real.sqrt (Real.pi / 18)) ^ 2 ≤ 0.7 ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              nlinarith
            nlinarith [Real.sqrt_nonneg (Real.pi / 18)]
          have htheta_nonneg : 0 ≤ jacobiTheta (18 / m ^ 2) :=
            tsum_nonneg fun _ ↦ Real.exp_nonneg _
          calc Real.exp (1 / 2 : ℝ) * jacobiTheta (18 / m ^ 2)
              ≤ 1.65 * (1 + m * Real.sqrt (Real.pi / 18)) :=
                mul_le_mul exp_half_le_165 hgauss htheta_nonneg (by norm_num)
            _ = 1.65 + m * (1.65 * Real.sqrt (Real.pi / 18)) := by ring
            _ ≤ 0.3 * m + m * 0.7 := by nlinarith
            _ = m := by ring

private lemma lem_error_branch2_cumCard {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ^ d ≤ n) :
    let m : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹)
    let R : ℝ := (d : ℝ) * m ^ 2 / 36
    cumCard d (Nat.ceil R) ≤ n ∧ 0 < R ∧ m ^ d = (n : ℝ) := by
  intro m R
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_ge : (2 : ℝ) ^ d ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
  have hm_pow : m ^ d = (n : ℝ) := by
    dsimp only [m]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
  have hm_ge2 : 2 ≤ m := by
    have h2 : (2 : ℝ) ^ d ≤ m ^ d := by rw [hm_pow]; exact hn_ge
    by_contra hlt
    push Not at hlt
    have hm_nonneg : 0 ≤ m := Real.rpow_nonneg hn_pos.le _
    have hlt_pow : m ^ d < (2 : ℝ) ^ d := pow_lt_pow_left₀ hlt hm_nonneg (by omega)
    linarith
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let t : ℝ := 18 / m ^ 2
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have htR : t * R = (d : ℝ) * (1 / 2 : ℝ) := by
    dsimp only [t, R]; field_simp [(by linarith : m ≠ 0)]; ring
  have hcher : (cumCard d (Nat.ceil R) : ℝ) ≤ (n : ℝ) := by
    calc (cumCard d (Nat.ceil R) : ℝ)
        ≤ Real.exp (t * R) * (jacobiTheta t) ^ d := cumCard_ceil_le_chernoff ht_pos
      _ = (Real.exp (1 / 2 : ℝ)) ^ d * (jacobiTheta t) ^ d := by
          rw [htR, Real.exp_nat_mul]
      _ = (Real.exp (1 / 2 : ℝ) * jacobiTheta t) ^ d := by rw [mul_pow]
      _ ≤ m ^ d := pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _)
            (tsum_nonneg fun _ ↦ Real.exp_nonneg _)) (exp_half_mul_theta_le hm_ge2) d
      _ = (n : ℝ) := hm_pow
  exact ⟨by exact_mod_cast hcher, hR_pos, hm_pow⟩

/-- **Repaired Lemma `lem:error`, Branch 2 on `[-\pi, \pi]^d` (`main.tex:1148`)**:
For `d ≥ 1`, `n ≥ 2^d`, and `s > 0`, the `n`-th approximation number of
`id : PeriodicSobolev d s → L²(𝕋^d)` satisfies `a_n ≤ 6^s d^{-s/2} n^{-s/d}`. -/
theorem lem_error_periodic_branch2 {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ^ d ≤ n) {s : ℝ} (hs : 0 < s) :
    (approxNumber (periodicSobolevEmbedding d hd hs.le) n : ℝ) ≤
      (6 : ℝ) ^ s * (d : ℝ) ^ (-s / 2) * (n : ℝ) ^ (-s / (d : ℝ)) := by
  let m : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹)
  let R : ℝ := (d : ℝ) * m ^ 2 / 36
  rcases lem_error_branch2_cumCard hd hn with ⟨hcard, hR_pos, _⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ^ d ≤ (n : ℝ) := by exact_mod_cast hn
    exact lt_of_lt_of_le (by positivity) this
  have h1 := approxNumber_periodicSobolev_le_of_cumCard_le hd hs.le hcard
  refine h1.trans ?_
  have h2 : (1 + (Nat.ceil R : ℝ)) ^ (-s / 2) ≤ R ^ (-s / 2) :=
    Real.rpow_le_rpow_of_nonpos hR_pos (by linarith [Nat.le_ceil R]) (by linarith)
  refine h2.trans_eq ?_
  have hR_eq : R = ((36 : ℝ)⁻¹ * (d : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
    dsimp only [R, m]
    rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]
    have h2d : (d : ℝ)⁻¹ * 2 = (2 : ℝ) / (d : ℝ) := by ring
    rw [h2d]; ring
  rw [hR_eq, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) hd_pos.le, ← Real.rpow_mul hn_pos.le]
  have h36 : ((36 : ℝ)⁻¹) ^ (-s / 2) = (6 : ℝ) ^ s := by
    have h1 : (36 : ℝ)⁻¹ = (6 : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
    rw [h1, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hnd : (2 : ℝ) / (d : ℝ) * (-s / 2) = -s / (d : ℝ) := by ring
  rw [h36, hnd]

/-- **Lemma `lem:error`, Branch 1 on `[0, 1]^d` (`UnitTorusSobolev`, verbatim `4^s`)**:
For `d ≥ 2`, `d ≤ n ≤ 2^d`, and `s > 0`, `a_n(UnitTorusSobolev d s → L²(𝕋^d))` satisfies the
verbatim `4^s` bound. -/
theorem lem_error_unitTorus_branch1 {d n : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) (hn2d : n ≤ 2 ^ d)
    {s : ℝ} (hs : 0 < s) :
    (approxNumber (unitTorusSobolevEmbedding d (by omega) hs.le) n : ℝ) ≤
      (4 : ℝ) ^ s *
        (Real.logb 2 (1 + (d : ℝ) / Real.logb 2 n) / Real.logb 2 n) ^ (s / 2) := by
  have hle : (approxNumber (unitTorusSobolevEmbedding d (by omega) hs.le) n : ℝ) ≤
      (approxNumber (periodicSobolevEmbedding d (by omega) hs.le) n : ℝ) := by
    rw [approxNumber_unitTorusSobolevEmbedding_eq, approxNumber_periodicSobolevEmbedding_eq]
    exact inv_anti₀ (sobolevWeight_pos d s _) (sobolevWeight_le_unitTorusWeight d hs.le _)
  exact hle.trans (lem_error_periodic_branch1 hd2 hdn hn2d hs)

/-- **Lemma `lem:error`, Branch 2 on `[0, 1]^d` (`UnitTorusSobolev`, verbatim `4^s`)**:
For `d ≥ 1`, `n ≥ 2^d`, and `s > 0`, `a_n(UnitTorusSobolev d s → L²(𝕋^d))` satisfies the
verbatim `4^s` bound `a_n ≤ 4^s d^{-s/2} n^{-s/d}` (matching Kühn–Sickel–Ullrich 2015). -/
theorem lem_error_unitTorus_branch2 {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ^ d ≤ n) {s : ℝ} (hs : 0 < s) :
    (approxNumber (unitTorusSobolevEmbedding d hd hs.le) n : ℝ) ≤
      (4 : ℝ) ^ s * (d : ℝ) ^ (-s / 2) * (n : ℝ) ^ (-s / (d : ℝ)) := by
  let m : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹)
  let R : ℝ := (d : ℝ) * m ^ 2 / 36
  rcases lem_error_branch2_cumCard hd hn with ⟨hcard, hR_pos, _⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ^ d ≤ (n : ℝ) := by exact_mod_cast hn
    exact lt_of_lt_of_le (by positivity) this
  have h1 := approxNumber_unitTorusSobolev_le_of_cumCard_le hd hs.le hcard
  refine h1.trans ?_
  have hbase_le : (d : ℝ) * m ^ 2 ≤ 1 + (2 * Real.pi) ^ 2 * (Nat.ceil R : ℝ) := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h2pi_sq : 36 ≤ (2 * Real.pi) ^ 2 := by nlinarith
    have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have hmul : 36 * R ≤ (2 * Real.pi) ^ 2 * (Nat.ceil R : ℝ) :=
      mul_le_mul h2pi_sq hceil hR_pos.le (by positivity)
    have h36R : 36 * R = (d : ℝ) * m ^ 2 := by
      change 36 * ((d : ℝ) * m ^ 2 / 36) = (d : ℝ) * m ^ 2; ring
    linarith
  have hdm2_pos : 0 < (d : ℝ) * m ^ 2 := by positivity
  have h2 : (1 + (2 * Real.pi) ^ 2 * (Nat.ceil R : ℝ)) ^ (-s / 2) ≤
      ((d : ℝ) * m ^ 2) ^ (-s / 2) :=
    Real.rpow_le_rpow_of_nonpos hdm2_pos hbase_le (by linarith)
  refine h2.trans ?_
  have hdm2_eq : ((d : ℝ) * m ^ 2) ^ (-s / 2) =
      (d : ℝ) ^ (-s / 2) * (n : ℝ) ^ (-s / (d : ℝ)) := by
    have hm2 : m ^ 2 = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      dsimp only [m]
      rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    rw [hm2, Real.mul_rpow hd_pos.le (by positivity), ← Real.rpow_mul hn_pos.le]
    congr 2; ring
  rw [hdm2_eq]
  have h4s_ge : (1 : ℝ) ≤ (4 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs.le
  calc (d : ℝ) ^ (-s / 2) * (n : ℝ) ^ (-s / (d : ℝ))
      = 1 * ((d : ℝ) ^ (-s / 2) * (n : ℝ) ^ (-s / (d : ℝ))) := by ring
    _ ≤ (4 : ℝ) ^ s * ((d : ℝ) ^ (-s / 2) * (n : ℝ) ^ (-s / (d : ℝ))) :=
        mul_le_mul_of_nonneg_right h4s_ge (by positivity)
    _ = (4 : ℝ) ^ s * (d : ℝ) ^ (-s / 2) * (n : ℝ) ^ (-s / (d : ℝ)) := by ring

/-! ### Theorem 2 (`\label{thm2}`, `main.tex:382-399, 1156-1316`) -/

private lemma card_l1_ball_le (d M : ℕ) :
    ((cubeFreqs d M).filter fun j ↦ ∑ l : Fin d, (j l).natAbs ≤ M).card ≤ (2 * d + 1) ^ M := by
  induction M with
  | zero =>
    have hsub : ((cubeFreqs d 0).filter fun j ↦ ∑ l : Fin d, (j l).natAbs ≤ 0) ⊆ {0} := by
      intro j hj
      rw [Finset.mem_singleton]
      have hsum0 : ∑ l : Fin d, (j l).natAbs = 0 :=
        Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hj).2
      funext l
      have hl0 : (j l).natAbs = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum0) l (Finset.mem_univ l)
      exact Int.natAbs_eq_zero.mp hl0
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ M ih =>
    let BM := (cubeFreqs d M).filter fun j ↦ ∑ l : Fin d, (j l).natAbs ≤ M
    let stepPlus : Fin d → Finset (Fin d → ℤ) :=
      fun l ↦ BM.image fun j ↦ j + Pi.single l (1 : ℤ)
    let stepMinus : Fin d → Finset (Fin d → ℤ) :=
      fun l ↦ BM.image fun j ↦ j - Pi.single l (1 : ℤ)
    let U : Finset (Fin d → ℤ) :=
      BM ∪ (Finset.univ.biUnion stepPlus ∪ Finset.univ.biUnion stepMinus)
    have hsub : ((cubeFreqs d (M + 1)).filter fun j ↦ ∑ l : Fin d, (j l).natAbs ≤ M + 1) ⊆ U := by
      intro j hj
      have hsum : ∑ l : Fin d, (j l).natAbs ≤ M + 1 := (Finset.mem_filter.mp hj).2
      by_cases hleM : ∑ l : Fin d, (j l).natAbs ≤ M
      · apply Finset.mem_union_left
        rw [Finset.mem_filter, mem_cubeFreqs_iff]
        refine ⟨fun l ↦ ?_, hleM⟩
        have hl : (j l).natAbs ≤ M :=
          (Finset.single_le_sum (f := fun i : Fin d ↦ (j i).natAbs) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ l)).trans hleM
        constructor <;> omega
      · apply Finset.mem_union_right
        have hex : ∃ l : Fin d, j l ≠ 0 := by
          by_contra hall
          push Not at hall
          have h0 : ∑ l : Fin d, (j l).natAbs = 0 := Finset.sum_eq_zero fun l _ ↦ by simp [hall l]
          omega
        rcases hex with ⟨l₀, hl₀⟩
        rcases lt_or_gt_of_ne hl₀ with hneg | hpos
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          let e₀ : Fin d → ℤ := Pi.single l₀ (1 : ℤ)
          refine ⟨l₀, Finset.mem_univ l₀, Finset.mem_image.mpr ⟨j + e₀, ?_, ?_⟩⟩
          · rw [Finset.mem_filter, mem_cubeFreqs_iff]
            have hsum' : ∑ l : Fin d, (j l + e₀ l).natAbs ≤ M := by
              have hdec : (j l₀ + 1).natAbs + 1 = (j l₀).natAbs := by omega
              have hrew : (∑ l : Fin d, (j l + e₀ l).natAbs) + 1 =
                  ∑ l : Fin d, (j l).natAbs := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
                have hrest : ∑ l ∈ Finset.univ.erase l₀, (j l + e₀ l).natAbs =
                    ∑ l ∈ Finset.univ.erase l₀, (j l).natAbs :=
                  Finset.sum_congr rfl fun l hl ↦ by
                    simp only [e₀, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl), add_zero]
                simp only [e₀, Pi.single_eq_same]
                rw [hrest]
                omega
              omega
            refine ⟨fun l ↦ ?_, hsum'⟩
            have hl : (j l + e₀ l).natAbs ≤ M :=
              (Finset.single_le_sum (f := fun i : Fin d ↦ (j i + e₀ i).natAbs)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hsum'
            change -(M : ℤ) ≤ j l + e₀ l ∧ j l + e₀ l ≤ (M : ℤ)
            constructor <;> omega
          · ext l; simp [e₀]
        · apply Finset.mem_union_left
          rw [Finset.mem_biUnion]
          let e₀ : Fin d → ℤ := Pi.single l₀ (1 : ℤ)
          refine ⟨l₀, Finset.mem_univ l₀, Finset.mem_image.mpr ⟨j - e₀, ?_, ?_⟩⟩
          · rw [Finset.mem_filter, mem_cubeFreqs_iff]
            have hsum' : ∑ l : Fin d, (j l - e₀ l).natAbs ≤ M := by
              have hdec : (j l₀ - 1).natAbs + 1 = (j l₀).natAbs := by omega
              have hrew : (∑ l : Fin d, (j l - e₀ l).natAbs) + 1 =
                  ∑ l : Fin d, (j l).natAbs := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
                have hrest : ∑ l ∈ Finset.univ.erase l₀, (j l - e₀ l).natAbs =
                    ∑ l ∈ Finset.univ.erase l₀, (j l).natAbs :=
                  Finset.sum_congr rfl fun l hl ↦ by
                    simp only [e₀, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl), sub_zero]
                simp only [e₀, Pi.single_eq_same]
                rw [hrest]
                omega
              omega
            refine ⟨fun l ↦ ?_, hsum'⟩
            have hl : (j l - e₀ l).natAbs ≤ M :=
              (Finset.single_le_sum (f := fun i : Fin d ↦ (j i - e₀ i).natAbs)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hsum'
            change -(M : ℤ) ≤ j l - e₀ l ∧ j l - e₀ l ≤ (M : ℤ)
            constructor <;> omega
          · ext l; simp [e₀]
    have hcard_U : U.card ≤ (2 * d + 1) * BM.card := by
      have h1 := Finset.card_union_le BM
        (Finset.univ.biUnion stepPlus ∪ Finset.univ.biUnion stepMinus)
      have h2 := Finset.card_union_le (Finset.univ.biUnion stepPlus) (Finset.univ.biUnion stepMinus)
      have h3 : (Finset.univ.biUnion stepPlus).card ≤ d * BM.card := by
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ l : Fin d, (stepPlus l).card
            ≤ ∑ _l : Fin d, BM.card := Finset.sum_le_sum fun l _ ↦ Finset.card_image_le
          _ = d * BM.card := by simp
      have h4 : (Finset.univ.biUnion stepMinus).card ≤ d * BM.card := by
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ l : Fin d, (stepMinus l).card
            ≤ ∑ _l : Fin d, BM.card := Finset.sum_le_sum fun l _ ↦ Finset.card_image_le
          _ = d * BM.card := by simp
      calc U.card
          ≤ BM.card + (Finset.univ.biUnion stepPlus ∪ Finset.univ.biUnion stepMinus).card := h1
        _ ≤ BM.card +
              ((Finset.univ.biUnion stepPlus).card + (Finset.univ.biUnion stepMinus).card) :=
            Nat.add_le_add_left h2 _
        _ ≤ BM.card + (d * BM.card + d * BM.card) :=
            Nat.add_le_add_left (Nat.add_le_add h3 h4) _
        _ = (2 * d + 1) * BM.card := by ring
    calc ((cubeFreqs d (M + 1)).filter fun j ↦ ∑ l : Fin d, (j l).natAbs ≤ M + 1).card
        ≤ U.card := Finset.card_le_card hsub
      _ ≤ (2 * d + 1) * BM.card := hcard_U
      _ ≤ (2 * d + 1) * (2 * d + 1) ^ M := Nat.mul_le_mul_left _ ih
      _ = (2 * d + 1) ^ (M + 1) := by ring

private lemma theorem2_core {d : ℕ} (hd : 1 ≤ d) {s ε B : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (u : PeriodicSobolev d s) (hu : ‖u‖ ≤ B)
    (f : (Fin d → ℝ) → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (cubePi d)))
    (hf_range : ∀ x ∈ cubePi d, f x ∈ Set.Icc (0 : ℝ) 1)
    (hf_eq : (periodicSobolevEmbedding d hd hs.le u : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaar d]
      fun t ↦ (f (torusToCubePi d t) : ℂ)) :
    ∃ (n m : ℕ) (hm : 1 ≤ m)
      (freqs : Fin n → Fin d → ℤ) (θ : StatePrepParams m) (φ : Fin n → ℝ) (a : ℝ),
      1 ≤ n ∧
      n < 2 ^ m ∧
      (n : ℝ) ≤ ((d : ℝ) + 1 / ε) ^ (16 * (1 / ε) ^ (2 / s)) ∧
      m = Nat.clog 2 (n + 1) ∧
      2 ^ m ≤ 2 * n ∧
      0 < a ∧
      (∀ x, (saqnnCompiledCircuit m hm θ freqs φ x).IsOver elementaryGateSet) ∧
      (∀ x, (LayeredCircuit.ofSequential (saqnnCompiledCircuit m hm θ freqs φ x)).depth ≤
        n * (32 * m + 5) + 2 ^ (m + 2) + 32 * m + 1) ∧
      (∑ i : Fin m, Fintype.card (Fin i.val → Bool)) + n ≤ 3 * n ∧
      Continuous (fun x ↦
        saqnnOutput a (saqnnCompiledCircuit m hm θ freqs φ x).matrix) ∧
      eLpNorm (fun t ↦
          saqnnOutput a (saqnnCompiledCircuit m hm θ freqs φ
            (torusToCubePi d t)).matrix - f (torusToCubePi d t)) 2 (torusHaar d) ≤
        ENNReal.ofReal (B * ε) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1eps_pos : 0 < 1 / ε := by positivity
  have hbase_gt1 : 1 < (d : ℝ) + 1 / ε := by linarith
  have hexp_pos : 0 < 16 * (1 / ε) ^ (2 / s) := by positivity
  -- Choose the finite frequency set `S` and cardinality `n`
  have hS_exists : ∃ S : Finset (Fin d → ℤ),
      1 ≤ S.card ∧
      (S.card : ℝ) ≤ ((d : ℝ) + 1 / ε) ^ (16 * (1 / ε) ^ (2 / s)) ∧
      (∀ j ∉ S, (sobolevWeight d s j)⁻¹ ≤ ε) := by
    by_cases hε1 : 1 ≤ ε
    · refine ⟨{0}, by simp, ?_, fun j _ ↦ ?_⟩
      · simpa using Real.one_le_rpow hbase_gt1.le hexp_pos.le
      · exact (inv_le_one_of_one_le₀ (one_le_sobolevWeight d hs.le j)).trans hε1
    · push Not at hε1
      let M : ℕ := Nat.floor ((1 / ε) ^ (2 / s))
      let S : Finset (Fin d → ℤ) :=
        (cubeFreqs d M).filter fun j ↦ freqNormSq d j ≤ M
      have h0_mem : (0 : Fin d → ℤ) ∈ S := by
        rw [Finset.mem_filter, mem_cubeFreqs_iff]
        refine ⟨fun l ↦ ?_, by simp⟩
        simp only [Pi.zero_apply]
        constructor <;> omega
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
      have hS_sub_l1 : S ⊆ (cubeFreqs d M).filter fun j ↦ ∑ l : Fin d, (j l).natAbs ≤ M := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨hj.1, ?_⟩
        rw [freqNormSq_eq] at hj
        refine (Finset.sum_le_sum fun l _ ↦ ?_).trans hj.2
        nlinarith
      have hS_card : S.card ≤ (2 * d + 1) ^ M :=
        (Finset.card_le_card hS_sub_l1).trans (card_l1_ball_le d M)
      have hS_bound : (S.card : ℝ) ≤ ((d : ℝ) + 1 / ε) ^ (16 * (1 / ε) ^ (2 / s)) := by
        have h1 : (S.card : ℝ) ≤ ((2 * (d : ℝ) + 1) ^ M) := by exact_mod_cast hS_card
        have h2d1 : 2 * (d : ℝ) + 1 ≤ ((d : ℝ) + 1 / ε) ^ 2 := by
          have h1eps_gt1 : 1 < 1 / ε := (one_lt_div hε).mpr hε1
          nlinarith [sq_nonneg (d : ℝ)]
        have h2 : (2 * (d : ℝ) + 1) ^ M ≤ (((d : ℝ) + 1 / ε) ^ 2) ^ M :=
          pow_le_pow_left₀ (by positivity) h2d1 M
        have h3 : (((d : ℝ) + 1 / ε) ^ 2) ^ M = ((d : ℝ) + 1 / ε) ^ (2 * (M : ℝ)) := by
          rw [← pow_mul, ← Real.rpow_natCast]
          congr 1; push_cast; ring
        have hM_le : (M : ℝ) ≤ (1 / ε) ^ (2 / s) := Nat.floor_le (by positivity)
        have h4 : ((d : ℝ) + 1 / ε) ^ (2 * (M : ℝ)) ≤
            ((d : ℝ) + 1 / ε) ^ (16 * (1 / ε) ^ (2 / s)) :=
          Real.rpow_le_rpow_of_exponent_le hbase_gt1.le (by linarith)
        exact h1.trans (h2.trans (h3.trans_le h4))
      refine ⟨S, hS_pos, hS_bound, fun j hj ↦ ?_⟩
      have hgtM : M < freqNormSq d j := by
        by_contra hle
        push Not at hle
        apply hj
        rw [Finset.mem_filter, mem_cubeFreqs_iff]
        refine ⟨fun l ↦ ?_, hle⟩
        have h1 : (j l).natAbs ≤ (j l).natAbs ^ 2 := by nlinarith
        have h2 : (j l).natAbs ^ 2 ≤ freqNormSq d j := by
          rw [freqNormSq_eq]
          exact Finset.single_le_sum (f := fun i : Fin d ↦ (j i).natAbs ^ 2)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
        constructor <;> omega
      have hfloor_lt : (1 / ε) ^ (2 / s) < (1 + (freqNormSq d j : ℝ)) := by
        have hlt1 : (1 / ε) ^ (2 / s) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
        have hge1 : (M : ℝ) + 1 ≤ (freqNormSq d j : ℝ) := by exact_mod_cast hgtM
        linarith
      have hpow_lt : (1 / ε) ≤ sobolevWeight d s j := by
        rw [sobolevWeight_eq]
        have h1 : ((1 / ε) ^ (2 / s)) ^ (s / 2) ≤ (1 + (freqNormSq d j : ℝ)) ^ (s / 2) :=
          Real.rpow_le_rpow (by positivity) hfloor_lt.le (by linarith)
        have h2 : ((1 / ε) ^ (2 / s)) ^ (s / 2) = 1 / ε := by
          rw [← Real.rpow_mul (by positivity)]
          have : (2 / s) * (s / 2) = 1 := by field_simp [hs.ne']
          rw [this, Real.rpow_one]
        rwa [h2] at h1
      have hinv := inv_anti₀ h1eps_pos hpow_lt
      simpa [one_div] using hinv
  rcases hS_exists with ⟨S, hS_pos, hS_bound, hS_tail⟩
  let n : ℕ := S.card
  let m : ℕ := Nat.clog 2 (n + 1)
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hz : m = 0 := by omega
    have hle : n + 1 ≤ 2 ^ 0 := hz ▸ Nat.le_pow_clog (by norm_num) (n + 1)
    omega
  have hn_lt : n < 2 ^ m := by
    have hle : n + 1 ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) (n + 1)
    omega
  have h2m_le : 2 ^ m ≤ 2 * n := by
    have hlt_prev : 2 ^ (m - 1) < n + 1 := by
      have hm_gt : m - 1 < m := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hm_gt
    have hle_prev : 2 ^ (m - 1) ≤ n := by omega
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  let e : Fin n ≃ {j : Fin d → ℤ // j ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let freqs : Fin n → Fin d → ℤ := fun r ↦ (e r).1
  let coeffs : Fin n → ℂ := fun r ↦ u.coeff (freqs r)
  let a : ℝ := max (∑ r : Fin n, ‖coeffs r‖) 1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha_ge : ∑ r : Fin n, ‖coeffs r‖ ≤ a := le_max_left _ _
  rcases saqnnCompiledCircuit_exists_params m hm1 hn_lt freqs coeffs ha_pos ha_ge with
    ⟨θ, φ, hcomp⟩
  refine ⟨n, m, hm1, freqs, θ, φ, a, hS_pos, hn_lt, hS_bound, rfl, h2m_le, ha_pos,
    fun x ↦ (hcomp x).1, fun x ↦ (hcomp x).2.1, ?_, ?_, ?_⟩
  · rw [statePrepParamCount_eq]
    omega
  · have hfn_eq : (fun x ↦
        saqnnOutput a (saqnnCompiledCircuit m hm1 θ freqs φ x).matrix) =
        fun x ↦ ‖∑ r : Fin n, coeffs r *
          Complex.exp (Complex.I * ((∑ l : Fin d, (freqs r l : ℝ) * x l : ℝ) : ℂ))‖ :=
      funext fun x ↦ (hcomp x).2.2
    rw [hfn_eq]
    fun_prop
  · -- L^2 error bound via Hilbert-space Fourier truncation on `S`
    let gLp : Lp ℂ 2 (torusHaar d) := periodicSobolevEmbedding d hd hs.le u
    let pLp : Lp ℂ 2 (torusHaar d) :=
      ∑ j ∈ S, u.coeff j • UnitAddTorus.mFourierLp (d := Fin d) 2 j
    have hnorm_diff_Lp : ‖gLp - pLp‖ ≤ B * ε := by
      have hrepr : ∀ j : Fin d → ℤ,
          (UnitAddTorus.mFourierBasis (d := Fin d)).repr (gLp - pLp) j =
            if j ∈ S then 0 else u.coeff j := by
        intro j
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, UnitAddTorus.mFourierBasis_repr,
          mFourierCoeff_periodicSobolevEmbedding]
        have hp_repr : (UnitAddTorus.mFourierBasis (d := Fin d)).repr pLp j =
            if j ∈ S then u.coeff j else 0 := by
          dsimp only [pLp]
          rw [map_sum]
          have hsum_apply : ∀ (T : Finset (Fin d → ℤ)),
              ((∑ k ∈ T, (UnitAddTorus.mFourierBasis (d := Fin d)).repr
                (u.coeff k • UnitAddTorus.mFourierLp (d := Fin d) 2 k)) :
                lp (fun _ : Fin d → ℤ ↦ ℂ) 2) j =
                ∑ k ∈ T, u.coeff k * (if k = j then 1 else 0) := by
            intro T
            induction T using Finset.cons_induction with
            | empty => simp
            | cons k s hk ih =>
              rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
              congr 1
              rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
              congr 1
              have hbas : UnitAddTorus.mFourierLp (d := Fin d) 2 k =
                  UnitAddTorus.mFourierBasis (d := Fin d) k := by
                rw [UnitAddTorus.coe_mFourierBasis]
              rw [hbas, HilbertBasis.repr_self]
              by_cases hkj : k = j
              · subst hkj; simp
              · simp [hkj, lp.single_apply]
          rw [hsum_apply S]
          by_cases hjS : j ∈ S
          · rw [Finset.sum_eq_single j]
            · simp [hjS]
            · intro k _ hkj; simp [hkj]
            · intro h; exact absurd hjS h
          · simp only [hjS, ↓reduceIte]
            exact Finset.sum_eq_zero fun k hk ↦ by
              have hkj : k ≠ j := fun h ↦ hjS (h ▸ hk)
              simp [hkj]
        rw [hp_repr]
        by_cases hjS : j ∈ S <;> simp [hjS]
      -- Compare `‖repr (gLp - pLp)‖` against `ε * ‖u.toℓ2‖`
      have hcoord_le : ∀ j : Fin d → ℤ,
          ‖(UnitAddTorus.mFourierBasis (d := Fin d)).repr (gLp - pLp) j‖ ≤
            ‖((ε : ℂ) • u.toℓ2) j‖ := by
        intro j
        rw [lp.coeFn_smul, Pi.smul_apply, hrepr j, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hε.le]
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte, norm_zero]
          positivity
        · simp only [hjS, ↓reduceIte]
          rw [WeightedTorusSobolev.coeff_eq, Complex.real_smul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (sobolevWeight_pos d s j).le)]
          exact mul_le_mul_of_nonneg_right (hS_tail j hjS) (norm_nonneg _)
      have hnorm_le : ‖(UnitAddTorus.mFourierBasis (d := Fin d)).repr (gLp - pLp)‖ ≤
          ‖(ε : ℂ) • u.toℓ2‖ := by
        have hsq : ‖(UnitAddTorus.mFourierBasis (d := Fin d)).repr (gLp - pLp)‖ ^ (2 : ℝ) ≤
            ‖(ε : ℂ) • u.toℓ2‖ ^ (2 : ℝ) := by
          have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
            ((UnitAddTorus.mFourierBasis (d := Fin d)).repr (gLp - pLp))
          have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
            ((ε : ℂ) • u.toℓ2)
          simp only [ENNReal.toReal_ofNat] at h1 h2
          rw [h1, h2]
          refine Summable.tsum_le_tsum
            (fun j ↦ Real.rpow_le_rpow (norm_nonneg _) (hcoord_le j) (by norm_num))
            (by simpa [ENNReal.toReal_ofNat] using
              ((lp.memℓp ((UnitAddTorus.mFourierBasis (d := Fin d)).repr (gLp - pLp))).summable
                (by norm_num)))
            (by simpa [ENNReal.toReal_ofNat] using
              ((lp.memℓp ((ε : ℂ) • u.toℓ2)).summable (by norm_num)))
        rw [Real.rpow_two, Real.rpow_two] at hsq
        nlinarith [norm_nonneg ((UnitAddTorus.mFourierBasis (d := Fin d)).repr (gLp - pLp)),
          norm_nonneg ((ε : ℂ) • u.toℓ2)]
      rw [LinearIsometryEquiv.norm_map] at hnorm_le
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le,
        WeightedTorusSobolev.norm_toℓ2] at hnorm_le
      exact hnorm_le.trans (by nlinarith)
    -- Identify `pLp` a.e. with the Fourier sum implemented by `saqnnCompiledCircuit`
    let fS : (Fin d → ℝ) → ℂ := fun x ↦
      ∑ r : Fin n, coeffs r *
        Complex.exp (Complex.I * ((∑ l : Fin d, (freqs r l : ℝ) * x l : ℝ) : ℂ))
    have hp_ae : (pLp : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaar d]
        fun t ↦ fS (torusToCubePi d t) := by
      have hsum_ae : ∀ T : Finset (Fin d → ℤ),
          ((∑ j ∈ T, u.coeff j • UnitAddTorus.mFourierLp (d := Fin d) 2 j :
            Lp ℂ 2 (torusHaar d)) : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaar d]
          fun t ↦ ∑ j ∈ T, u.coeff j * UnitAddTorus.mFourier j t := by
        intro T
        induction T using Finset.cons_induction with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 (torusHaar d)] with t ht
          rw [Finset.sum_empty, ht, Pi.zero_apply, Finset.sum_empty]
        | cons k s hk ih =>
          rw [Finset.sum_cons]
          filter_upwards [Lp.coeFn_add (u.coeff k • UnitAddTorus.mFourierLp (d := Fin d) 2 k)
            (∑ j ∈ s, u.coeff j • UnitAddTorus.mFourierLp (d := Fin d) 2 j),
            Lp.coeFn_smul (u.coeff k) (UnitAddTorus.mFourierLp (d := Fin d) 2 k),
            UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 k, ih] with t hadd hsmul hfour hs_t
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hfour, hs_t, Finset.sum_cons]
      filter_upwards [hsum_ae S] with t ht
      rw [ht]
      dsimp only [fS, coeffs, freqs]
      rw [← Finset.sum_coe_sort S]
      symm
      refine (Equiv.sum_comp e fun j ↦ u.coeff j.1 *
        Complex.exp (Complex.I *
          ((∑ l : Fin d, (j.1 l : ℝ) * torusToCubePi d t l : ℝ) : ℂ))).trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mFourier_eq_exp_torusToCubePi]
    have hdiff_ae : ((gLp - pLp : Lp ℂ 2 (torusHaar d)) : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaar d]
        fun t ↦ (f (torusToCubePi d t) : ℂ) - fS (torusToCubePi d t) := by
      filter_upwards [Lp.coeFn_sub gLp pLp, hf_eq, hp_ae] with t hsub hft hpt
      rw [hsub, Pi.sub_apply, hft, hpt]
    have hmeas_lhs : AEStronglyMeasurable (fun t ↦
        saqnnOutput a (saqnnCompiledCircuit m hm1 θ freqs φ
          (torusToCubePi d t)).matrix - f (torusToCubePi d t)) (torusHaar d) := by
      have hfn : (fun t ↦
          saqnnOutput a (saqnnCompiledCircuit m hm1 θ freqs φ
            (torusToCubePi d t)).matrix - f (torusToCubePi d t)) =
          fun t ↦ ‖fS (torusToCubePi d t)‖ - f (torusToCubePi d t) := by
        funext t; rw [(hcomp (torusToCubePi d t)).2.2]
      rw [hfn]
      have hmeas_fS : Measurable (fun t : UnitAddTorus (Fin d) ↦ ‖fS (torusToCubePi d t)‖) := by
        have hcont : Continuous (fun x : Fin d → ℝ ↦ ‖fS x‖) := by
          unfold fS; fun_prop
        exact hcont.measurable.comp (measurable_torusToCubePi d)
      have hqmp : QuasiMeasurePreserving (torusToCubePi d) (torusHaar d)
          (volume.restrict (cubePi d)) := by
        rw [torusHaar_eq_volume]
        exact ⟨(measurable_torusToCubePi d).aemeasurable, by
          intro s hs
          by_contra hne
          have hmeas_s : MeasurableSet (toMeasurable (volume.restrict (cubePi d)) s) :=
            measurableSet_toMeasurable _ _
          have hsub_s : s ⊆ toMeasurable (volume.restrict (cubePi d)) s :=
            subset_toMeasurable _ _
          have hvol_t : (volume.restrict (cubePi d))
              (toMeasurable (volume.restrict (cubePi d)) s) = 0 := by
            rw [measure_toMeasurable]; exact hs
          have hpre_t : (volume : Measure (UnitAddTorus (Fin d)))
              (torusToCubePi d ⁻¹' toMeasurable (volume.restrict (cubePi d)) s) = 0 := by
            have hind_t : ((toMeasurable (volume.restrict (cubePi d)) s).indicator
                (fun _ : Fin d → ℝ ↦ (1 : ℝ))) =ᵐ[volume.restrict (cubePi d)] 0 := by
              rw [Filter.EventuallyEq, ae_iff]
              refine measure_mono_null (fun x hx ↦ ?_) hvol_t
              by_contra hxt; exact hx (by simp [hxt])
            have hcomp_t := eLpNorm_comp_torusToCubePi d
              (aestronglyMeasurable_const.congr hind_t.symm)
            rw [eLpNorm_congr_ae hind_t, eLpNorm_zero, mul_zero] at hcomp_t
            have hz := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hcomp_t
            rw [Filter.EventuallyEq, ae_iff] at hz
            refine measure_mono_null (fun t ht ↦ ?_) hz
            simp only [Set.mem_preimage] at ht
            simp [ht]
          have hmap_le : Measure.map (torusToCubePi d)
              (volume : Measure (UnitAddTorus (Fin d))) s ≤
              Measure.map (torusToCubePi d) (volume : Measure (UnitAddTorus (Fin d)))
                (toMeasurable (volume.restrict (cubePi d)) s) :=
            measure_mono hsub_s
          rw [Measure.map_apply (measurable_torusToCubePi d) hmeas_s, hpre_t] at hmap_le
          exact hne (le_antisymm hmap_le zero_le)⟩
      exact hmeas_fS.aestronglyMeasurable.sub (hf_meas.comp_quasiMeasurePreserving hqmp)
    have hpoint : ∀ t : UnitAddTorus (Fin d),
        ‖saqnnOutput a (saqnnCompiledCircuit m hm1 θ freqs φ
          (torusToCubePi d t)).matrix - f (torusToCubePi d t)‖ ≤
          ‖(f (torusToCubePi d t) : ℂ) - fS (torusToCubePi d t)‖ := by
      intro t
      rw [(hcomp (torusToCubePi d t)).2.2, Real.norm_eq_abs]
      have hf0 : 0 ≤ f (torusToCubePi d t) := (hf_range _ (torusToCubePi_mem_cubePi d t)).1
      have hnorm_f : ‖(f (torusToCubePi d t) : ℂ)‖ = f (torusToCubePi d t) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hf0]
      conv_lhs => rw [← hnorm_f]
      rw [norm_sub_rev]
      exact abs_norm_sub_norm_le (fS (torusToCubePi d t)) (f (torusToCubePi d t) : ℂ)
    have hmono := eLpNorm_mono_ae (p := 2) hmeas_lhs (Filter.Eventually.of_forall hpoint)
    refine hmono.trans ?_
    rw [← eLpNorm_congr_ae hdiff_ae]
    have hnorm_eq : eLpNorm (gLp - pLp : Lp ℂ 2 (torusHaar d)) 2 (torusHaar d) =
        ENNReal.ofReal ‖gLp - pLp‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (gLp - pLp))]
    rw [hnorm_eq]
    exact ENNReal.ofReal_le_ofReal hnorm_diff_Lp

/-- **Theorem 2 (`\label{thm2}`, `main.tex:382-399`, normalized torus `L²(𝕋^d)`)**:
Every periodic Sobolev function `f` in the unit ball of `PeriodicSobolev d s` (`‖u‖ ≤ 1`) with
values in `[0, 1]` can be approximated to `L²(𝕋^d)` error `≤ ε` by a compiled `2 * m`-qubit
`{1-qubit, CNOT}` SAQNN circuit (`saqnnCompiledCircuit`) with `n ≤ (d + 1/ε)^{16 (1/ε)^{2/s}}`,
width `2 * m` (`m = ⌈log₂(n + 1)⌉`), layered depth `≤ n(32m + 5) + 2^{m+2} + 32m + 1 = O(n log n)`,
and parameter count `(2^m - 1) + n ≤ 3n = O(n)`. -/
theorem theorem2_sobolev_saqnn_torus {d : ℕ} (hd : 1 ≤ d) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (u : PeriodicSobolev d s) (hu : ‖u‖ ≤ 1)
    (f : (Fin d → ℝ) → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (cubePi d)))
    (hf_range : ∀ x ∈ cubePi d, f x ∈ Set.Icc (0 : ℝ) 1)
    (hf_eq : (periodicSobolevEmbedding d hd hs.le u : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaar d]
      fun t ↦ (f (torusToCubePi d t) : ℂ)) :
    ∃ (n m : ℕ) (hm : 1 ≤ m)
      (freqs : Fin n → Fin d → ℤ) (θ : StatePrepParams m) (φ : Fin n → ℝ) (a : ℝ),
      1 ≤ n ∧
      n < 2 ^ m ∧
      (n : ℝ) ≤ ((d : ℝ) + 1 / ε) ^ (16 * (1 / ε) ^ (2 / s)) ∧
      m = Nat.clog 2 (n + 1) ∧
      2 ^ m ≤ 2 * n ∧
      0 < a ∧
      (∀ x, (saqnnCompiledCircuit m hm θ freqs φ x).IsOver elementaryGateSet) ∧
      (∀ x, (LayeredCircuit.ofSequential (saqnnCompiledCircuit m hm θ freqs φ x)).depth ≤
        n * (32 * m + 5) + 2 ^ (m + 2) + 32 * m + 1) ∧
      (∑ i : Fin m, Fintype.card (Fin i.val → Bool)) + n ≤ 3 * n ∧
      eLpNorm (fun t ↦
          saqnnOutput a (saqnnCompiledCircuit m hm θ freqs φ
            (torusToCubePi d t)).matrix - f (torusToCubePi d t)) 2 (torusHaar d) ≤
        ENNReal.ofReal ε := by
  rcases theorem2_core hd hs hε u hu f hf_meas hf_range hf_eq with
    ⟨n, m, hm, freqs, θ, φ, a, hn1, hn, hn_bd, hm_eq, h2m, ha_pos, hover, hdepth, hparam, _, htor⟩
  exact ⟨n, m, hm, freqs, θ, φ, a, hn1, hn, hn_bd, hm_eq, h2m, ha_pos, hover, hdepth, hparam,
    by simpa [one_mul] using htor⟩

/-- **Theorem 2 (`\label{thm2}`, `main.tex:382-399`, unnormalized `L²([-\pi, \pi]^d)`)**:
Every periodic Sobolev function `f : [-\pi, \pi]^d → [0, 1]` in the unnormalized `H^s`
unit ball (`(2π)^{d/2} ‖u‖_{PeriodicSobolev} ≤ 1`, matching `main.tex:817, 822`) can be
approximated to unnormalized `L²([-\pi, \pi]^d)` error `≤ ε` by a compiled `2 * m`-qubit
`{1-qubit, CNOT}` SAQNN circuit (`saqnnCompiledCircuit`) with `n ≤ (d + 1/ε)^{16 (1/ε)^{2/s}}`,
width `2 * m = O(log n)`, layered depth `≤ n(32m + 5) + 2^{m+2} + 32m + 1 = O(n log n)`, and
parameter count `(2^m - 1) + n ≤ 3n = O(n)`. -/
theorem theorem2_sobolev_saqnn {d : ℕ} (hd : 1 ≤ d) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (u : PeriodicSobolev d s) (hu : (2 * Real.pi) ^ ((d : ℝ) / 2) * ‖u‖ ≤ 1)
    (f : (Fin d → ℝ) → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (cubePi d)))
    (hf_range : ∀ x ∈ cubePi d, f x ∈ Set.Icc (0 : ℝ) 1)
    (hf_eq : (periodicSobolevEmbedding d hd hs.le u : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaar d]
      fun t ↦ (f (torusToCubePi d t) : ℂ)) :
    ∃ (n m : ℕ) (hm : 1 ≤ m)
      (freqs : Fin n → Fin d → ℤ) (θ : StatePrepParams m) (φ : Fin n → ℝ) (a : ℝ),
      1 ≤ n ∧
      n < 2 ^ m ∧
      (n : ℝ) ≤ ((d : ℝ) + 1 / ε) ^ (16 * (1 / ε) ^ (2 / s)) ∧
      m = Nat.clog 2 (n + 1) ∧
      2 ^ m ≤ 2 * n ∧
      0 < a ∧
      (∀ x, (saqnnCompiledCircuit m hm θ freqs φ x).IsOver elementaryGateSet) ∧
      (∀ x, (LayeredCircuit.ofSequential (saqnnCompiledCircuit m hm θ freqs φ x)).depth ≤
        n * (32 * m + 5) + 2 ^ (m + 2) + 32 * m + 1) ∧
      (∑ i : Fin m, Fintype.card (Fin i.val → Bool)) + n ≤ 3 * n ∧
      eLpNorm (fun x ↦
          saqnnOutput a (saqnnCompiledCircuit m hm θ freqs φ x).matrix - f x) 2
        (volume.restrict (cubePi d)) ≤ ENNReal.ofReal ε := by
  have hscale_pos : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
  have hu' : ‖u‖ ≤ ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ := by
    rw [← inv_mul_cancel₀ hscale_pos.ne'] at *
    nlinarith [inv_pos.mpr hscale_pos]
  rcases theorem2_core hd hs hε u hu' f hf_meas hf_range hf_eq with
    ⟨n, m, hm, freqs, θ, φ, a, hn1, hn, hn_bd, hm_eq, h2m, ha_pos, hover, hdepth, hparam,
      hcont, htor⟩
  refine ⟨n, m, hm, freqs, θ, φ, a, hn1, hn, hn_bd, hm_eq, h2m, ha_pos, hover, hdepth, hparam, ?_⟩
  have hmeas_diff : AEStronglyMeasurable (fun x ↦
      saqnnOutput a (saqnnCompiledCircuit m hm θ freqs φ x).matrix - f x)
      (volume.restrict (cubePi d)) :=
    hcont.aestronglyMeasurable.sub hf_meas
  rw [torusHaar_eq_volume] at htor
  have hcomp := eLpNorm_comp_torusToCubePi d hmeas_diff
  change eLpNorm ((fun x ↦
      saqnnOutput a (saqnnCompiledCircuit m hm θ freqs φ x).matrix - f x) ∘
      torusToCubePi d) 2 (volume : Measure (UnitAddTorus (Fin d))) ≤
      ENNReal.ofReal (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * ε) at htor
  rw [hcomp] at htor
  have hpow_eq : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹) := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [hpow_eq] at htor
  have hmul : ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / 2)) *
      (ENNReal.ofReal (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹) *
        eLpNorm (fun x ↦
          saqnnOutput a (saqnnCompiledCircuit m hm θ freqs φ x).matrix - f x) 2
          (volume.restrict (cubePi d))) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / 2)) *
        ENNReal.ofReal (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * ε) :=
    mul_le_mul_of_nonneg_left htor zero_le
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ hscale_pos.ne',
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
    mul_inv_cancel₀ hscale_pos.ne', one_mul] at hmul
  exact hmul

end Papers.arxiv_2602_09718
