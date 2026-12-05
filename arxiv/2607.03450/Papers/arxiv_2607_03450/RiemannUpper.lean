module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorina Barza, Martin Lind, "A variation on
   the Pólya-Segő principle in one dimension", arXiv:2607.03450,
   https://arxiv.org/abs/2607.03450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Defs.Filter

/-!
# Regularity and Upper Variation Bound for Riemann's Function

Defines Riemann's function `riemannFunc` and establishes its global $(1/2)$-Hölder continuity,
continuity, $2$-periodicity, and finite Wiener $p$-variation on $[0, 2]$ for every $p > 4 / 3$
completely under standard Lean axioms.

## Main declarations

- `riemannFunc`, `riemannFunc_def`: definition and unfolding of Riemann's function.
- `riemannFunc_holderWith`, `riemannFunc_continuous`, `riemannFunc_periodic`: basic regularity
  and $2$-periodicity.
- `hasFinitePVariationOn_riemannFunc_of_gt`: finite $p$-variation on `[0, 2]` for $4 / 3 < p$.

## Source correspondence

Corresponds to `PolyaSzegoNew.tex`, Section 4.1 (`\label{riemann}`
and the upper bound in `\label{p-var-R}`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2607_03450

/-! ### Definition, Hölder continuity, and periodicity of Riemann's function -/

/-- Riemann's nondifferentiable function `∑' n : ℕ, sin (π * (n + 1)^2 * x) / (n + 1)^2`. -/
@[expose] noncomputable def riemannFunc (x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2)

/-- Definitional unfolding of `riemannFunc`. -/
theorem riemannFunc_def (x : ℝ) :
    riemannFunc x = ∑' n : ℕ, Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2) :=
  rfl

/-- Summability of `1 / (n + 1)^2` over `ℕ`. -/
lemma summable_one_div_sq : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ 2) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma tsum_one_div_sq_tail_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, 1 / (((N : ℝ) + k + 1) ^ 2) ≤ 1 / (N : ℝ) := by
  have hle : ∀ k : ℕ,
      1 / (((N : ℝ) + k + 1) ^ 2) ≤ 1 / ((N : ℝ) + k) - 1 / ((N : ℝ) + k + 1) := fun k ↦ by
    have hNk : (0 : ℝ) < (N : ℝ) + k := by positivity
    have hNk1 : (0 : ℝ) < (N : ℝ) + k + 1 := by positivity
    rw [div_sub_div _ _ hNk.ne' hNk1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum : HasSum (fun k : ℕ ↦ 1 / ((N : ℝ) + k) - 1 / ((N : ℝ) + k + 1)) (1 / (N : ℝ)) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).mpr ?_
    · rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · have htel : ∀ m : ℕ, (∑ k ∈ Finset.range m,
          (1 / ((N : ℝ) + k) - 1 / ((N : ℝ) + k + 1))) = 1 / (N : ℝ) - 1 / ((N : ℝ) + m) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [htel]
      have hlim := (tendsto_const_nhds (x := (N : ℝ)⁻¹)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop))
      rw [sub_zero] at hlim; simpa only [one_div] using hlim
  have hs : Summable fun k : ℕ ↦ 1 / (((N : ℝ) + k + 1) ^ 2) := by
    convert (summable_nat_add_iff N).mpr summable_one_div_sq using 2 with k; push_cast; ring
  exact (hs.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq

/-- Upper bound `∑' n : ℕ, 1 / (n + 1)^2 ≤ 2`. -/
lemma tsum_one_div_sq_le_two : ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ 2) ≤ 2 := by
  have hsplit := summable_one_div_sq.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at hsplit
  have htail : ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := by
    have h1 := tsum_one_div_sq_tail_le (N := 1) le_rfl
    rw [Nat.cast_one, one_div, inv_one] at h1
    refine le_of_eq_of_le (tsum_congr fun k ↦ ?_) h1; congr 2; push_cast; ring
  linarith

/-- Absolute summability of the terms defining `riemannFunc x`. -/
lemma summable_riemannTerm (x : ℝ) :
    Summable fun n : ℕ ↦ Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2) :=
  summable_one_div_sq.of_norm_bounded fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos.le

private lemma abs_riemannFunc_le_two (x : ℝ) : |riemannFunc x| ≤ 2 := by
  rw [riemannFunc_def, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (summable_riemannTerm x).norm).trans ?_
  refine ((summable_riemannTerm x).norm.tsum_le_tsum (fun n ↦ ?_) summable_one_div_sq).trans
    tsum_one_div_sq_le_two
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos.le

private lemma floor_inv_sqrt_bounds {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    let M := Nat.floor (d ^ (-(1 / 2 : ℝ)))
    1 ≤ M ∧ (M : ℝ) ≤ d ^ (-(1 / 2 : ℝ)) ∧ 1 / (M : ℝ) ≤ 2 * d ^ (1 / 2 : ℝ) := by
  intro M
  have hsqrt : 1 ≤ d ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hd.le, one_le_inv₀ (Real.rpow_pos_of_pos hd _)]
    exact Real.rpow_le_one hd.le hd1 (by norm_num)
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hsqrt
  have hlt : d ^ (-(1 / 2 : ℝ)) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle1 : 1 / (M : ℝ) ≤ 2 / ((M : ℝ) + 1) := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hle2 : 2 / ((M : ℝ) + 1) ≤ 2 / d ^ (-(1 / 2 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hlt.le
  rw [Real.rpow_neg hd.le, div_inv_eq_mul] at hle2
  exact ⟨hM1, Nat.floor_le (by positivity), hle1.trans hle2⟩

/-- Riemann's function is globally `(1 / 2)`-Hölder continuous. -/
theorem riemannFunc_holderWith : ∃ C : ℝ≥0, HolderWith C (1 / 2 : ℝ≥0) riemannFunc := by
  let C : ℝ≥0 := ⟨Real.pi + 4, by positivity⟩
  refine ⟨C, fun x y ↦ ?_⟩
  have hdist : dist (riemannFunc x) (riemannFunc y) ≤ (C : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
    rw [Real.dist_eq, Real.dist_eq]
    change |riemannFunc x - riemannFunc y| ≤ (Real.pi + 4) * |x - y| ^ (1 / 2 : ℝ)
    rcases eq_or_ne x y with rfl | hxy
    · simp
    set d := |x - y|; have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxy)
    by_cases hd1 : 1 ≤ d
    · have := abs_sub (riemannFunc x) (riemannFunc y)
      have := Real.one_le_rpow hd1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith [abs_riemannFunc_le_two x, abs_riemannFunc_le_two y, Real.pi_pos]
    · obtain ⟨hN1, hN_le, hinvN⟩ := floor_inv_sqrt_bounds hd (not_le.mp hd1).le
      set N := Nat.floor (d ^ (-(1 / 2 : ℝ)))
      let term : ℕ → ℝ := fun n ↦ (Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) -
        Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * y)) / ((n + 1 : ℝ) ^ 2)
      have hs_diff : Summable term := by
        convert (summable_riemannTerm x).sub (summable_riemannTerm y) using 2 with n
        dsimp [term]; ring
      have hdiff : riemannFunc x - riemannFunc y = ∑' n : ℕ, term n := by
        rw [riemannFunc_def, riemannFunc_def,
          ← (summable_riemannTerm x).tsum_sub (summable_riemannTerm y)]
        exact tsum_congr fun n ↦ by dsimp [term]; ring
      rw [hdiff, ← hs_diff.sum_add_tsum_nat_add N]
      have hhead : |∑ n ∈ Finset.range N, term n| ≤ Real.pi * d ^ (1 / 2 : ℝ) := by
        calc |∑ n ∈ Finset.range N, term n|
            ≤ ∑ n ∈ Finset.range N, |term n| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range N, Real.pi * d := Finset.sum_le_sum fun n _ ↦ by
              have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
              dsimp only [term]; rw [abs_div, abs_of_pos hn]
              refine (div_le_div_of_nonneg_right (Real.abs_sin_sub_sin_le _ _) hn.le).trans_eq ?_
              rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
              dsimp only [d]; field_simp [hn.ne']
          _ ≤ d ^ (-(1 / 2 : ℝ)) * (Real.pi * d) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; gcongr
          _ = Real.pi * (d ^ (-(1 / 2 : ℝ)) * d ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = Real.pi * d ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hd]; norm_num
      have htail : |∑' k : ℕ, term (k + N)| ≤ 4 * d ^ (1 / 2 : ℝ) := by
        have hs_tail := (summable_nat_add_iff N).mpr hs_diff
        have hs_bd : Summable fun k : ℕ ↦ 2 * (1 / (((N : ℝ) + k + 1) ^ 2)) := by
          refine Summable.mul_left 2 ?_
          convert (summable_nat_add_iff N).mpr summable_one_div_sq using 2 with k; push_cast; ring
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hs_tail.norm).trans
          ((hs_tail.norm.tsum_le_tsum (fun k ↦ ?_) hs_bd).trans ?_)
        · have hk : (0 : ℝ) < ((N : ℝ) + k + 1) ^ 2 := by positivity
          dsimp only [term]
          rw [Real.norm_eq_abs, abs_div, Nat.cast_add, add_comm (k : ℝ) (N : ℝ),
            abs_of_pos hk, mul_one_div]
          refine div_le_div_of_nonneg_right ?_ hk.le
          linarith [abs_sub (Real.sin (Real.pi * (((N : ℝ) + k + 1) ^ 2) * x))
            (Real.sin (Real.pi * (((N : ℝ) + k + 1) ^ 2) * y)),
            Real.abs_sin_le_one (Real.pi * (((N : ℝ) + k + 1) ^ 2) * x),
            Real.abs_sin_le_one (Real.pi * (((N : ℝ) + k + 1) ^ 2) * y)]
        · rw [tsum_mul_left]
          linarith [mul_le_mul_of_nonneg_left (tsum_one_div_sq_tail_le hN1)
            (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [abs_add_le (∑ n ∈ Finset.range N, term n) (∑' k : ℕ, term (k + N))]
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [edist_dist, edist_dist, hcoe]
  calc ENNReal.ofReal (dist (riemannFunc x) (riemannFunc y))
      ≤ ENNReal.ofReal ((C : ℝ) * dist x y ^ (1 / 2 : ℝ)) := ENNReal.ofReal_le_ofReal hdist
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]

/-- Riemann's function is continuous everywhere on `ℝ`. -/
theorem riemannFunc_continuous : Continuous riemannFunc :=
  riemannFunc_holderWith.choose_spec.continuous (by norm_num)

/-- Riemann's function is `2`-periodic. -/
theorem riemannFunc_periodic : Function.Periodic riemannFunc 2 := fun x ↦ by
  simp only [riemannFunc_def]
  refine tsum_congr fun n ↦ ?_
  rw [show Real.pi * ((n + 1 : ℝ) ^ 2) * (x + 2) =
      Real.pi * ((n + 1 : ℝ) ^ 2) * x + (((n + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_add_nat_mul_two_pi]

/-! ### Upper bound: finite `p`-variation on `[0, 2]` for `p > 4 / 3` -/

private lemma continuous_sum_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfs := continuous_sum_of_mem s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
      (hfs.intervalIntegrable a b), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegral_mono_sub {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : ∀ t, 0 ≤ φ t)
    {a b c d : ℝ} (hac : a ≤ c) (_hcd : c ≤ d) (hdb : d ≤ b) :
    ∫ t in c..d, φ t ≤ ∫ t in a..b, φ t := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hφ.intervalIntegrable (μ := volume) a c) (hφ.intervalIntegrable (μ := volume) c b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hφ.intervalIntegrable (μ := volume) c d) (hφ.intervalIntegrable (μ := volume) d b)
  linarith [intervalIntegral.integral_nonneg (μ := volume) hac fun t _ ↦ hφ0 t,
    intervalIntegral.integral_nonneg (μ := volume) hdb fun t _ ↦ hφ0 t]

private noncomputable def riemannPartSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2)

private lemma riemannPartSum_continuous (N : ℕ) : Continuous (riemannPartSum N) := by
  unfold riemannPartSum; fun_prop

private lemma abs_riemannFunc_sub_partSum_le {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |riemannFunc x - riemannPartSum N x| ≤ 1 / (N : ℝ) := by
  have hsub : riemannFunc x - riemannPartSum N x =
      ∑' k : ℕ, Real.sin (Real.pi * (((N : ℝ) + k + 1) ^ 2) * x) / (((N : ℝ) + k + 1) ^ 2) := by
    rw [riemannFunc_def, riemannPartSum, ← (summable_riemannTerm x).sum_add_tsum_nat_add N,
      add_sub_cancel_left]
    exact tsum_congr fun k ↦ by push_cast; ring_nf
  rw [hsub, ← Real.norm_eq_abs]
  have hs_tail : Summable fun k : ℕ ↦
      Real.sin (Real.pi * (((N : ℝ) + k + 1) ^ 2) * x) / (((N : ℝ) + k + 1) ^ 2) := by
    convert (summable_nat_add_iff N).mpr (summable_riemannTerm x) using 2 with k; push_cast; ring_nf
  have hs_bd : Summable fun k : ℕ ↦ 1 / (((N : ℝ) + k + 1) ^ 2) := by
    convert (summable_nat_add_iff N).mpr summable_one_div_sq using 2 with k; push_cast; ring
  refine (norm_tsum_le_tsum_norm hs_tail.norm).trans
    ((hs_tail.norm.tsum_le_tsum (fun k ↦ ?_) hs_bd).trans (tsum_one_div_sq_tail_le hN))
  have hk : (0 : ℝ) < ((N : ℝ) + k + 1) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hk]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hk.le

private lemma integral_cos_int_mul_pi (k : ℤ) :
    ∫ x in (0 : ℝ)..2, Real.cos (Real.pi * (k : ℝ) * x) = if k = 0 then 2 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hpi_k : Real.pi * (k : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * (k : ℝ) * x) / (Real.pi * (k : ℝ))
    have hF : ∀ x ∈ uIcc (0 : ℝ) 2, HasDerivAt F (Real.cos (Real.pi * (k : ℝ) * x)) x :=
      fun x _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * (k : ℝ) * t) (Real.pi * (k : ℝ)) x := by
          simpa using (hasDerivAt_id x).const_mul (Real.pi * (k : ℝ))
        simpa [F, mul_div_cancel_right₀ _ hpi_k] using
          ((Real.hasDerivAt_sin _).comp x hlin).div_const (Real.pi * (k : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 2)]
    have h2 : Real.sin (Real.pi * (k : ℝ) * 2) = 0 := by
      rw [show Real.pi * (k : ℝ) * 2 = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    simp [F, h2]

private lemma integral_cos_sq_freq (i j : ℕ) :
    ∫ x in (0 : ℝ)..2, Real.cos (Real.pi * ((i + 1 : ℝ) ^ 2) * x) *
      Real.cos (Real.pi * ((j + 1 : ℝ) ^ 2) * x) = if i = j then 1 else 0 := by
  have heq : (fun x : ℝ ↦ Real.cos (Real.pi * ((i + 1 : ℝ) ^ 2) * x) *
      Real.cos (Real.pi * ((j + 1 : ℝ) ^ 2) * x)) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.cos (Real.pi * ((((i + 1 : ℤ) ^ 2 -
        (j + 1 : ℤ) ^ 2 : ℤ) : ℝ)) * x) +
        Real.cos (Real.pi * ((((i + 1 : ℤ) ^ 2 + (j + 1 : ℤ) ^ 2 : ℤ) : ℝ)) * x)) := by
    ext x; have h := Real.two_mul_cos_mul_cos (Real.pi * ((i + 1 : ℝ) ^ 2) * x)
      (Real.pi * ((j + 1 : ℝ) ^ 2) * x)
    rw [show Real.pi * ((i + 1 : ℝ) ^ 2) * x - Real.pi * ((j + 1 : ℝ) ^ 2) * x =
        Real.pi * ((((i + 1 : ℤ) ^ 2 - (j + 1 : ℤ) ^ 2 : ℤ) : ℝ)) * x by push_cast; ring,
      show Real.pi * ((i + 1 : ℝ) ^ 2) * x + Real.pi * ((j + 1 : ℝ) ^ 2) * x =
        Real.pi * ((((i + 1 : ℤ) ^ 2 + (j + 1 : ℤ) ^ 2 : ℤ) : ℝ)) * x by push_cast; ring] at h
    linarith
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 2)
    (Continuous.intervalIntegrable (by fun_prop) 0 2),
    integral_cos_int_mul_pi, integral_cos_int_mul_pi]
  have hplus : (i + 1 : ℤ) ^ 2 + (j + 1 : ℤ) ^ 2 ≠ 0 := by positivity
  have hminus : ((i + 1 : ℤ) ^ 2 - (j + 1 : ℤ) ^ 2 = 0) ↔ i = j :=
    ⟨fun h ↦ by have : (i + 1 : ℤ) ^ 2 = (j + 1 : ℤ) ^ 2 := sub_eq_zero.mp h; nlinarith,
      fun h ↦ by subst h; ring⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hplus), if_congr hminus rfl rfl]
  split_ifs <;> norm_num

private lemma integral_riemannPartSum_diff_sq (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ x in (0 : ℝ)..2, (riemannPartSum N (x + δ) - riemannPartSum N x) ^ 2 ≤
      (Real.pi ^ 2 + 32) * δ ^ (3 / 2 : ℝ) := by
  let a : ℕ → ℝ := fun n ↦
    2 * Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * δ / 2) / ((n + 1 : ℝ) ^ 2)
  have hdiff : ∀ x : ℝ, riemannPartSum N (x + δ) - riemannPartSum N x =
      ∑ n ∈ Finset.range N, a n * Real.cos (Real.pi * ((n + 1 : ℝ) ^ 2) * (x + δ / 2)) := by
    intro x; simp only [riemannPartSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← sub_div, Real.sin_sub_sin, show (Real.pi * ((n + 1 : ℝ) ^ 2) * (x + δ) -
      Real.pi * ((n + 1 : ℝ) ^ 2) * x) / 2 = Real.pi * ((n + 1 : ℝ) ^ 2) * δ / 2 by ring,
      show (Real.pi * ((n + 1 : ℝ) ^ 2) * (x + δ) + Real.pi * ((n + 1 : ℝ) ^ 2) * x) / 2 =
      Real.pi * ((n + 1 : ℝ) ^ 2) * (x + δ / 2) by ring]
    dsimp only [a]; ring
  have hsq_eq : (fun x : ℝ ↦ (riemannPartSum N (x + δ) - riemannPartSum N x) ^ 2) =
      fun x : ℝ ↦ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (a i * a j) * (Real.cos (Real.pi * ((i + 1 : ℝ) ^ 2) * (x + δ / 2)) *
          Real.cos (Real.pi * ((j + 1 : ℝ) ^ 2) * (x + δ / 2))) := by
    ext x; rw [hdiff x, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq_eq, intervalIntegral_finset_sum _ _ 0 2 fun _ _ ↦ by fun_prop]
  have hinter : ∀ i j : ℕ,
      ∫ x in (0 : ℝ)..2, (a i * a j) * (Real.cos (Real.pi * ((i + 1 : ℝ) ^ 2) * (x + δ / 2)) *
        Real.cos (Real.pi * ((j + 1 : ℝ) ^ 2) * (x + δ / 2))) =
        (a i * a j) * (if i = j then 1 else 0) := fun i j ↦ by
    rw [intervalIntegral.integral_const_mul]; congr 1
    let g : ℝ → ℝ := fun x ↦
      Real.cos (Real.pi * ((i + 1 : ℝ) ^ 2) * x) * Real.cos (Real.pi * ((j + 1 : ℝ) ^ 2) * x)
    have hg_per : Function.Periodic g 2 := fun x ↦ by
      dsimp only [g]
      rw [show Real.pi * ((i + 1 : ℝ) ^ 2) * (x + 2) =
          Real.pi * ((i + 1 : ℝ) ^ 2) * x + (((i + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.pi) by
          push_cast; ring,
        show Real.pi * ((j + 1 : ℝ) ^ 2) * (x + 2) =
          Real.pi * ((j + 1 : ℝ) ^ 2) * x + (((j + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
    change ∫ x in (0 : ℝ)..2, g (x + δ / 2) = _
    rw [intervalIntegral.integral_comp_add_right g (δ / 2), zero_add, add_comm 2 (δ / 2),
      hg_per.intervalIntegral_add_eq (δ / 2) 0, zero_add]
    exact integral_cos_sq_freq i j
  have hsum_eq : (∑ i ∈ Finset.range N, ∫ x in (0 : ℝ)..2, ∑ j ∈ Finset.range N,
      (a i * a j) * (Real.cos (Real.pi * ((i + 1 : ℝ) ^ 2) * (x + δ / 2)) *
        Real.cos (Real.pi * ((j + 1 : ℝ) ^ 2) * (x + δ / 2)))) =
      ∑ n ∈ Finset.range N, a n ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [intervalIntegral_finset_sum _ _ 0 2 fun _ _ ↦ by fun_prop]; simp_rw [hinter]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (fun hi' ↦ absurd hi hi')]
    simp [sq]
  rw [hsum_eq]
  obtain ⟨hM1, hM_le, hinvM⟩ := floor_inv_sqrt_bounds hδ0 hδ1
  set M := Nat.floor (δ ^ (-(1 / 2 : ℝ)))
  have hsplit : ∑ n ∈ Finset.range N, a n ^ 2 ≤
      ∑ n ∈ Finset.range M, a n ^ 2 + ∑ n ∈ Finset.Ico M (max M N), a n ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right M N))
      fun _ _ _ ↦ sq_nonneg _).trans_eq (Finset.sum_range_add_sum_Ico _ (le_max_left M N)).symm
  have hhead : ∑ n ∈ Finset.range M, a n ^ 2 ≤ Real.pi ^ 2 * δ ^ (3 / 2 : ℝ) := by
    have hterm : ∀ n : ℕ, a n ^ 2 ≤ Real.pi ^ 2 * δ ^ 2 := fun n ↦ by
      dsimp only [a]; have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
      have hsin0 := Real.abs_sin_sub_sin_le (Real.pi * ((n + 1 : ℝ) ^ 2) * δ / 2) 0
      simp only [Real.sin_zero, sub_zero] at hsin0
      have hsin : |Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * δ / 2)| ≤
          Real.pi * ((n + 1 : ℝ) ^ 2) * δ / 2 :=
        hsin0.trans_eq (abs_of_nonneg (by positivity))
      have habs : |2 * Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * δ / 2) / ((n + 1 : ℝ) ^ 2)| ≤
          Real.pi * δ := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos hn]
        refine (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsin (by norm_num)) hn.le).trans_eq ?_
        field_simp [hn.ne']
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    calc ∑ n ∈ Finset.range M, a n ^ 2
        ≤ ∑ _ ∈ Finset.range M, Real.pi ^ 2 * δ ^ 2 := Finset.sum_le_sum fun n _ ↦ hterm n
      _ = (M : ℝ) * (Real.pi ^ 2 * δ ^ 2) := by simp
      _ ≤ δ ^ (-(1 / 2 : ℝ)) * (Real.pi ^ 2 * δ ^ 2) := by gcongr
      _ = Real.pi ^ 2 * (δ ^ (-(1 / 2 : ℝ)) * δ ^ (2 : ℝ)) := by norm_cast; ring
      _ = Real.pi ^ 2 * δ ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hδ0]; norm_num
  have htail : ∑ n ∈ Finset.Ico M (max M N), a n ^ 2 ≤ 32 * δ ^ (3 / 2 : ℝ) := by
    have htel : ∀ n ∈ Finset.Ico M (max M N),
        a n ^ 2 ≤ 4 * (1 / (n : ℝ) ^ 3 - 1 / ((n : ℝ) + 1) ^ 3) := fun n hn ↦ by
      have hn1 : 1 ≤ n := hM1.trans (Finset.mem_Ico.mp hn).1
      have ha : a n ^ 2 ≤ 4 / ((n : ℝ) + 1) ^ 4 := by
        dsimp only [a]; rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsin : Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * δ / 2) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2).trans_eq (by norm_num)
        nlinarith
      have h1 : 1 / ((n : ℝ) + 1) ^ 4 ≤ 1 / (n : ℝ) ^ 3 - 1 / ((n : ℝ) + 1) ^ 3 := by
        have hn0 : (0 : ℝ) < n := by positivity
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity),
          show 1 * ((n : ℝ) + 1) ^ 3 - (n : ℝ) ^ 3 * 1 = 3 * (n : ℝ) ^ 2 + 3 * n + 1 by ring]
        have hdeg : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * n + 1) := by nlinarith
        calc 1 * ((n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 3)
            = (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 3 := one_mul _
          _ ≤ ((n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * n + 1) * ((n : ℝ) + 1) ^ 3 := by gcongr
          _ = (3 * (n : ℝ) ^ 2 + 3 * n + 1) * ((n : ℝ) + 1) ^ 4 := by ring
      linarith [ha, mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4),
        show 4 * (1 / ((n : ℝ) + 1) ^ 4) = 4 / ((n : ℝ) + 1) ^ 4 by ring]
    have hsum_tel : ∀ k : ℕ, M ≤ k → ∑ n ∈ Finset.Ico M k,
        (1 / (n : ℝ) ^ 3 - 1 / ((n : ℝ) + 1) ^ 3) = 1 / (M : ℝ) ^ 3 - 1 / (k : ℝ) ^ 3 := by
      intro k hk; induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; push_cast; ring
    calc ∑ n ∈ Finset.Ico M (max M N), a n ^ 2
        ≤ ∑ n ∈ Finset.Ico M (max M N), 4 * (1 / (n : ℝ) ^ 3 - 1 / ((n : ℝ) + 1) ^ 3) :=
          Finset.sum_le_sum htel
      _ = 4 * (1 / (M : ℝ) ^ 3 - 1 / ((max M N : ℕ) : ℝ) ^ 3) := by
          rw [← Finset.mul_sum, hsum_tel (max M N) (le_max_left M N)]
      _ ≤ 4 * (1 / (M : ℝ)) ^ 3 := by
          have : 0 ≤ 1 / ((max M N : ℕ) : ℝ) ^ 3 := by positivity
          linarith [show 1 / (M : ℝ) ^ 3 = (1 / (M : ℝ)) ^ 3 by ring]
      _ ≤ 4 * (2 * δ ^ (1 / 2 : ℝ)) ^ 3 := by gcongr
      _ = 32 * δ ^ (3 / 2 : ℝ) := by
          rw [show (4 : ℝ) * (2 * δ ^ (1 / 2 : ℝ)) ^ 3 = 32 * (δ ^ (1 / 2 : ℝ)) ^ (3 : ℕ) by ring,
            ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
  exact hsplit.trans ((add_le_add hhead htail).trans_eq (by ring))

private lemma integral_riemannFunc_diff_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ x in (0 : ℝ)..2, (riemannFunc (x + δ) - riemannFunc x) ^ 2 ≤
      (Real.pi ^ 2 + 32) * δ ^ (3 / 2 : ℝ) := by
  let g : ℝ → ℝ := fun x ↦ (riemannFunc (x + δ) - riemannFunc x) ^ 2
  let f : ℕ → ℝ → ℝ := fun N x ↦ (riemannPartSum N (x + δ) - riemannPartSum N x) ^ 2
  have hg_int : IntervalIntegrable g volume 0 2 :=
    ((riemannFunc_continuous.comp (continuous_id.add continuous_const)).sub
      riemannFunc_continuous).pow 2 |>.intervalIntegrable 0 2
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ∫ x in (0 : ℝ)..2, g x ≤ (Real.pi ^ 2 + 32) * δ ^ (3 / 2 : ℝ) + 40 / (N : ℝ) := by
    intro N hN
    have hf_int : IntervalIntegrable (f N) volume 0 2 :=
      (((riemannPartSum_continuous N).comp (continuous_id.add continuous_const)).sub
        (riemannPartSum_continuous N)).pow 2 |>.intervalIntegrable 0 2
    have hpt : ∀ x : ℝ, g x - f N x ≤ 20 / (N : ℝ) := fun x ↦ by
      have hN0 : (0 : ℝ) < N := by positivity
      have hS : ∀ y : ℝ, |riemannPartSum N y| ≤ 2 + 1 / (N : ℝ) := fun y ↦ by
        have := abs_sub (riemannFunc y) (riemannFunc y - riemannPartSum N y)
        rw [sub_sub_cancel] at this
        linarith [abs_riemannFunc_le_two y, abs_riemannFunc_sub_partSum_le hN y]
      have hsum_bd : |riemannFunc (x + δ) - riemannFunc x| +
          |riemannPartSum N (x + δ) - riemannPartSum N x| ≤ 10 := by
        have h3 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hN0.le
        linarith [abs_sub (riemannFunc (x + δ)) (riemannFunc x),
          abs_sub (riemannPartSum N (x + δ)) (riemannPartSum N x),
          abs_riemannFunc_le_two (x + δ), abs_riemannFunc_le_two x, hS (x + δ), hS x]
      have hdiff_bd : |(riemannFunc (x + δ) - riemannFunc x) -
          (riemannPartSum N (x + δ) - riemannPartSum N x)| ≤ 2 / (N : ℝ) := by
        rw [show (riemannFunc (x + δ) - riemannFunc x) -
            (riemannPartSum N (x + δ) - riemannPartSum N x) =
            (riemannFunc (x + δ) - riemannPartSum N (x + δ)) -
              (riemannFunc x - riemannPartSum N x) by ring]
        linarith [abs_sub (riemannFunc (x + δ) - riemannPartSum N (x + δ))
          (riemannFunc x - riemannPartSum N x),
          abs_riemannFunc_sub_partSum_le hN (x + δ), abs_riemannFunc_sub_partSum_le hN x,
          show (2 : ℝ) / N = 1 / N + 1 / N by ring]
      refine (le_abs_self _).trans ?_
      dsimp only [g, f]; rw [sq_sub_sq, abs_mul]
      calc |(_ + _)| * |(_ - _)|
          ≤ (|riemannFunc (x + δ) - riemannFunc x| +
              |riemannPartSum N (x + δ) - riemannPartSum N x|) * (2 / (N : ℝ)) :=
            mul_le_mul (abs_add_le _ _) hdiff_bd (abs_nonneg _) (by positivity)
        _ ≤ 10 * (2 / (N : ℝ)) := by gcongr
        _ = 20 / (N : ℝ) := by ring
    have hsplit : ∫ x in (0 : ℝ)..2, g x =
        (∫ x in (0 : ℝ)..2, f N x) + ∫ x in (0 : ℝ)..2, (g x - f N x) := by
      rw [← intervalIntegral.integral_add hf_int (hg_int.sub hf_int)]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    have hdiff_int : ∫ x in (0 : ℝ)..2, (g x - f N x) ≤ 40 / (N : ℝ) := by
      have hconst := intervalIntegral.integral_mono_on (by norm_num) (hg_int.sub hf_int)
        intervalIntegrable_const fun x _ ↦ hpt x
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hconst
      linarith [show 2 * (20 / (N : ℝ)) = 40 / (N : ℝ) by ring]
    have hps := integral_riemannPartSum_diff_sq N hδ0 hδ1
    dsimp only [g, f] at hsplit hdiff_int ⊢; linarith
  have htend : Tendsto (fun N : ℕ ↦ (Real.pi ^ 2 + 32) * δ ^ (3 / 2 : ℝ) + 40 / (N : ℝ))
      atTop (𝓝 ((Real.pi ^ 2 + 32) * δ ^ (3 / 2 : ℝ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at htend; exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hbound⟩)

private noncomputable def dyadic (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
private lemma dyadic_pos (k : ℕ) : 0 < dyadic k := by unfold dyadic; positivity
private lemma dyadic_le_one (k : ℕ) : dyadic k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
private lemma dyadic_succ (k : ℕ) : dyadic (k + 1) = dyadic k / 2 := by
  unfold dyadic; rw [pow_succ]; ring

private noncomputable def steklov (k : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ k * ∫ t in x..(x + dyadic k), riemannFunc t

private noncomputable def steklovDiff (k : ℕ) (x : ℝ) : ℝ := steklov (k + 1) x - steklov k x

private lemma steklov_eq_integral_add (k : ℕ) (x : ℝ) :
    steklov k x = (2 : ℝ) ^ k * ∫ u in (0 : ℝ)..dyadic k, riemannFunc (x + u) := by
  have h := intervalIntegral.integral_comp_add_right riemannFunc x (a := 0) (b := dyadic k)
  rw [zero_add, add_comm (dyadic k) x] at h
  rw [steklov, ← h]; congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by rw [add_comm]

private lemma hasDerivAt_steklov (k : ℕ) (x : ℝ) :
    HasDerivAt (steklov k) ((2 : ℝ) ^ k * (riemannFunc (x + dyadic k) - riemannFunc x)) x := by
  let F : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, riemannFunc t
  have hF : ∀ y : ℝ, HasDerivAt F (riemannFunc y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (riemannFunc_continuous.intervalIntegrable 0 y)
      (riemannFunc_continuous.stronglyMeasurableAtFilter _ _) riemannFunc_continuous.continuousAt
  have hsub : HasDerivAt (fun y : ℝ ↦ F (y + dyadic k) - F y)
      (riemannFunc (x + dyadic k) - riemannFunc x) x := by
    convert ((hF (x + dyadic k)).comp x ((hasDerivAt_id x).add_const (dyadic k))).sub (hF x) using 1
    · ext y; rfl
    · simp
  have heq : (fun y : ℝ ↦ (2 : ℝ) ^ k * (F (y + dyadic k) - F y)) = steklov k := by
    ext y; simp only [steklov, F]
    rw [intervalIntegral.integral_interval_sub_left
      (riemannFunc_continuous.intervalIntegrable 0 _)
      (riemannFunc_continuous.intervalIntegrable 0 _)]
  rw [← heq]; exact hsub.const_mul ((2 : ℝ) ^ k)

private lemma hasDerivAt_steklovDiff (k : ℕ) (x : ℝ) :
    HasDerivAt (steklovDiff k) (deriv (steklovDiff k) x) x := by
  have h := (hasDerivAt_steklov (k + 1) x).sub (hasDerivAt_steklov k x)
  rwa [← h.deriv] at h

private lemma deriv_steklovDiff_eq (k : ℕ) (x : ℝ) :
    deriv (steklovDiff k) x =
      (2 : ℝ) ^ (k + 1) * (riemannFunc (x + dyadic (k + 1)) - riemannFunc x) -
        (2 : ℝ) ^ k * (riemannFunc (x + dyadic k) - riemannFunc x) :=
  ((hasDerivAt_steklov (k + 1) x).sub (hasDerivAt_steklov k x)).deriv

private lemma continuous_steklovDiff (k : ℕ) : Continuous (steklovDiff k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_steklovDiff k x).continuousAt

private lemma continuous_deriv_steklovDiff (k : ℕ) : Continuous (deriv (steklovDiff k)) := by
  simp_rw [funext (deriv_steklovDiff_eq k)]
  have h1 := (riemannFunc_continuous.comp
    (by fun_prop : Continuous fun x : ℝ ↦ x + dyadic (k + 1))).sub riemannFunc_continuous
  have h2 := (riemannFunc_continuous.comp
    (by fun_prop : Continuous fun x : ℝ ↦ x + dyadic k)).sub riemannFunc_continuous
  exact (h1.const_mul _).sub (h2.const_mul _)

private lemma steklovDiff_eq_integral (k : ℕ) (x : ℝ) :
    steklovDiff k x = (2 : ℝ) ^ k * ∫ u in (0 : ℝ)..dyadic (k + 1),
      (riemannFunc (x + u) - riemannFunc (x + u + dyadic (k + 1))) := by
  rw [steklovDiff, steklov_eq_integral_add (k + 1) x, steklov_eq_integral_add k x]
  have hhalf : dyadic k = dyadic (k + 1) + dyadic (k + 1) := by rw [dyadic_succ]; ring
  have hc1 : Continuous fun u : ℝ ↦ riemannFunc (x + u) :=
    riemannFunc_continuous.comp (continuous_const.add continuous_id)
  have hc2 : Continuous fun u : ℝ ↦ riemannFunc (x + u + dyadic (k + 1)) :=
    riemannFunc_continuous.comp ((continuous_const.add continuous_id).add continuous_const)
  have hsplit : ∫ u in (0 : ℝ)..dyadic k, riemannFunc (x + u) =
      (∫ u in (0 : ℝ)..dyadic (k + 1), riemannFunc (x + u)) +
        ∫ u in dyadic (k + 1)..dyadic k, riemannFunc (x + u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable (μ := volume) 0 _)
      (hc1.intervalIntegrable (μ := volume) (dyadic (k + 1)) (dyadic k))).symm
  have hshift : ∫ u in dyadic (k + 1)..dyadic k, riemannFunc (x + u) =
      ∫ u in (0 : ℝ)..dyadic (k + 1), riemannFunc (x + u + dyadic (k + 1)) := by
    have h := intervalIntegral.integral_comp_add_right (fun u ↦ riemannFunc (x + u))
      (dyadic (k + 1)) (a := (0 : ℝ)) (b := dyadic (k + 1))
    rw [zero_add, ← hhalf] at h
    exact h.symm.trans (intervalIntegral.integral_congr fun u _ ↦ by ring_nf)
  rw [hsplit, hshift, pow_succ, show (2 : ℝ) ^ k * 2 * (∫ u in (0 : ℝ)..dyadic (k + 1),
      riemannFunc (x + u)) - (2 : ℝ) ^ k * ((∫ u in (0 : ℝ)..dyadic (k + 1), riemannFunc (x + u)) +
      ∫ u in (0 : ℝ)..dyadic (k + 1), riemannFunc (x + u + dyadic (k + 1))) =
      (2 : ℝ) ^ k * ((∫ u in (0 : ℝ)..dyadic (k + 1), riemannFunc (x + u)) -
      ∫ u in (0 : ℝ)..dyadic (k + 1), riemannFunc (x + u + dyadic (k + 1))) by ring,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) 0 _)
      (hc2.intervalIntegrable (μ := volume) 0 _)]

private lemma sq_integral_le_mul_integral_sq {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    (∫ u in (0 : ℝ)..δ, f u) ^ 2 ≤ δ * ∫ u in (0 : ℝ)..δ, f u ^ 2 := by
  let m : ℝ := (∫ u in (0 : ℝ)..δ, f u) / δ
  have hint1 : IntervalIntegrable f volume 0 δ := hf.intervalIntegrable 0 δ
  have hint2 : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 δ := (hf.pow 2).intervalIntegrable 0 δ
  have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..δ, (f u - m) ^ 2 :=
    intervalIntegral.integral_nonneg hδ.le fun u _ ↦ sq_nonneg _
  rw [show (fun u : ℝ ↦ (f u - m) ^ 2) = fun u ↦ f u ^ 2 - 2 * m * f u + m ^ 2 by ext; ring,
    intervalIntegral.integral_add (hint2.sub (hint1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hint2 (hint1.const_mul _), intervalIntegral.integral_const_mul]
    at hnonneg
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnonneg
  rw [show 2 * m * ∫ x in (0 : ℝ)..δ, f x = 2 * ((∫ u in (0 : ℝ)..δ, f u) ^ 2 / δ) by
      dsimp only [m]; ring,
    show δ * m ^ 2 = (∫ u in (0 : ℝ)..δ, f u) ^ 2 / δ by dsimp only [m]; field_simp [hδ.ne']]
    at hnonneg
  exact ((div_le_iff₀ hδ).mp (by linarith)).trans_eq (mul_comm _ _)

private lemma integral_steklovDiff_sq_le (k : ℕ) :
    ∫ x in (0 : ℝ)..2, steklovDiff k x ^ 2 ≤ ((Real.pi ^ 2 + 32) / 4) * dyadic k ^ (3 / 2 : ℝ) := by
  let δ := dyadic (k + 1)
  have hδ0 : 0 < δ := dyadic_pos (k + 1)
  let G : ℝ → ℝ → ℝ := fun x u ↦ (riemannFunc (x + u) - riemannFunc (x + u + δ)) ^ 2
  have hG_cont : Continuous (Function.uncurry G) :=
    ((riemannFunc_continuous.comp (continuous_fst.add continuous_snd)).sub
      (riemannFunc_continuous.comp
        ((continuous_fst.add continuous_snd).add continuous_const))).pow 2
  have hpt : ∀ x : ℝ, steklovDiff k x ^ 2 ≤ ((2 : ℝ) ^ k / 2) * ∫ u in (0 : ℝ)..δ, G x u := by
    intro x; rw [steklovDiff_eq_integral, mul_pow]
    have hc_u : Continuous fun u : ℝ ↦ riemannFunc (x + u) - riemannFunc (x + u + δ) :=
      (riemannFunc_continuous.comp (continuous_const.add continuous_id)).sub
        (riemannFunc_continuous.comp ((continuous_const.add continuous_id).add continuous_const))
    have hcs := sq_integral_le_mul_integral_sq hc_u hδ0
    calc ((2 : ℝ) ^ k) ^ 2 *
          (∫ u in (0 : ℝ)..δ, (riemannFunc (x + u) - riemannFunc (x + u + δ))) ^ 2
        ≤ ((2 : ℝ) ^ k) ^ 2 * (δ * ∫ u in (0 : ℝ)..δ, G x u) := by gcongr
      _ = ((2 : ℝ) ^ k / 2) * ∫ u in (0 : ℝ)..δ, G x u := by
          rw [show δ = (1 / 2 : ℝ) ^ k / 2 from dyadic_succ k]
          calc ((2 : ℝ) ^ k) ^ 2 * ((1 / 2 : ℝ) ^ k / 2 *
                ∫ u in (0 : ℝ)..(1 / 2 : ℝ) ^ k / 2, G x u)
              = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ k / 2 *
                  ∫ u in (0 : ℝ)..(1 / 2 : ℝ) ^ k / 2, G x u) := by ring
            _ = _ := by rw [← mul_pow]; norm_num
  have hmono : ∫ x in (0 : ℝ)..2, steklovDiff k x ^ 2 ≤
      ((2 : ℝ) ^ k / 2) * ∫ x in (0 : ℝ)..2, ∫ u in (0 : ℝ)..δ, G x u := by
    rw [← intervalIntegral.integral_const_mul]
    have hcont_int := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (a₀ := (0 : ℝ)) (b₀ := δ) hG_cont
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_steklovDiff k).pow 2 |>.intervalIntegrable (μ := volume) 0 2)
      ((hcont_int.const_mul _).intervalIntegrable (μ := volume) 0 2) fun x _ ↦ hpt x
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc 0 2)).prod (volume.restrict (Ioc 0 δ))) := by
    rw [Measure.prod_restrict]
    exact ((hG_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).integrable
  have hswap : ∫ x in (0 : ℝ)..2, ∫ u in (0 : ℝ)..δ, G x u =
      ∫ u in (0 : ℝ)..δ, ∫ x in (0 : ℝ)..2, G x u := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_of_le hδ0.le]
    exact MeasureTheory.integral_integral_swap hG_int
  have hper_int : ∀ u : ℝ, ∫ x in (0 : ℝ)..2, G x u ≤ (Real.pi ^ 2 + 32) * δ ^ (3 / 2 : ℝ) :=
    fun u ↦ by
      let phi : ℝ → ℝ := fun y ↦ (riemannFunc (y + δ) - riemannFunc y) ^ 2
      have hphi_per : Function.Periodic phi 2 := fun y ↦ by
        dsimp only [phi]
        rw [show y + 2 + δ = (y + δ) + 2 by ring, riemannFunc_periodic, riemannFunc_periodic]
      rw [show ∫ x in (0 : ℝ)..2, G x u = ∫ y in u..(u + 2), phi y by
        rw [show (fun x : ℝ ↦ G x u) = fun x ↦ phi (x + u) by ext x; dsimp [G, phi]; ring,
          intervalIntegral.integral_comp_add_right phi u, zero_add, add_comm 2 u],
        hphi_per.intervalIntegral_add_eq u 0, zero_add]
      exact integral_riemannFunc_diff_sq hδ0 (dyadic_le_one (k + 1))
  have hint_u : ∫ u in (0 : ℝ)..δ, ∫ x in (0 : ℝ)..2, G x u ≤
      δ * ((Real.pi ^ 2 + 32) * δ ^ (3 / 2 : ℝ)) := by
    have hG_swap : Continuous (Function.uncurry fun u x ↦ G x u) :=
      ((riemannFunc_continuous.comp (continuous_snd.add continuous_fst)).sub
        (riemannFunc_continuous.comp
          ((continuous_snd.add continuous_fst).add continuous_const))).pow 2
    have h1 := intervalIntegral.integral_mono_on hδ0.le
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (a₀ := (0 : ℝ)) (b₀ := 2) (f := fun u x ↦ G x u)
        hG_swap).intervalIntegrable (μ := volume) 0 δ)
      (intervalIntegrable_const : IntervalIntegrable _ volume 0 δ) fun u _ ↦ hper_int u
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1; exact h1
  have hdy : δ ≤ dyadic k := by dsimp [δ]; rw [dyadic_succ]; linarith [dyadic_pos k]
  calc ∫ x in (0 : ℝ)..2, steklovDiff k x ^ 2
      ≤ ((2 : ℝ) ^ k / 2) * ∫ u in (0 : ℝ)..δ, ∫ x in (0 : ℝ)..2, G x u := by
        rw [← hswap]; exact hmono
    _ ≤ ((2 : ℝ) ^ k / 2) * (δ * ((Real.pi ^ 2 + 32) * δ ^ (3 / 2 : ℝ))) := by gcongr
    _ = ((Real.pi ^ 2 + 32) / 4) * δ ^ (3 / 2 : ℝ) := by
        dsimp only [δ, dyadic]; rw [pow_succ]
        calc ((2 : ℝ) ^ k / 2) * ((1 / 2 : ℝ) ^ k * (1 / 2) * ((Real.pi ^ 2 + 32) *
              ((1 / 2 : ℝ) ^ k * (1 / 2)) ^ (3 / 2 : ℝ)))
            = (((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * ((Real.pi ^ 2 + 32) / 4)) *
                ((1 / 2 : ℝ) ^ k * (1 / 2)) ^ (3 / 2 : ℝ) := by ring
          _ = _ := by rw [← mul_pow]; norm_num
    _ ≤ ((Real.pi ^ 2 + 32) / 4) * dyadic k ^ (3 / 2 : ℝ) := by gcongr

private lemma integral_deriv_steklovDiff_sq_le (k : ℕ) :
    ∫ x in (0 : ℝ)..2, deriv (steklovDiff k) x ^ 2 ≤
      (10 * (Real.pi ^ 2 + 32)) * dyadic k ^ (-(1 / 2 : ℝ)) := by
  have hk_pos : 0 < dyadic k := dyadic_pos k
  let f₁ : ℝ → ℝ := fun x ↦ (riemannFunc (x + dyadic (k + 1)) - riemannFunc x) ^ 2
  let f₂ : ℝ → ℝ := fun x ↦ (riemannFunc (x + dyadic k) - riemannFunc x) ^ 2
  have hf₁ : Continuous f₁ :=
    ((riemannFunc_continuous.comp (continuous_id.add continuous_const)).sub
      riemannFunc_continuous).pow 2
  have hf₂ : Continuous f₂ :=
    ((riemannFunc_continuous.comp (continuous_id.add continuous_const)).sub
      riemannFunc_continuous).pow 2
  have hpt : ∀ x : ℝ, deriv (steklovDiff k) x ^ 2 ≤
      2 * ((2 : ℝ) ^ (2 * (k + 1)) * f₁ x + (2 : ℝ) ^ (2 * k) * f₂ x) := fun x ↦ by
    rw [deriv_steklovDiff_eq]
    have hsq : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
      nlinarith [sq_nonneg (a + b)]
    refine (hsq _ _).trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 1) 2, mul_comm k 2]
  have hmono : ∫ x in (0 : ℝ)..2, deriv (steklovDiff k) x ^ 2 ≤
      2 * (((2 : ℝ) ^ (2 * (k + 1)) * ∫ x in (0 : ℝ)..2, f₁ x) +
        (2 : ℝ) ^ (2 * k) * ∫ x in (0 : ℝ)..2, f₂ x) := by
    have hcont_rhs : Continuous fun x ↦ 2 * ((2 : ℝ) ^ (2 * (k + 1)) * f₁ x +
        (2 : ℝ) ^ (2 * k) * f₂ x) := ((hf₁.const_mul _).add (hf₂.const_mul _)).const_mul 2
    have hrhs := intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_deriv_steklovDiff k).pow 2 |>.intervalIntegrable (μ := volume) 0 2)
      (hcont_rhs.intervalIntegrable (μ := volume) 0 2) fun x _ ↦ hpt x
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((hf₁.intervalIntegrable 0 2).const_mul _) ((hf₂.intervalIntegrable 0 2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hrhs; exact hrhs
  have hI1 := integral_riemannFunc_diff_sq (dyadic_pos (k + 1)) (dyadic_le_one (k + 1))
  have hI2 : ∫ x in (0 : ℝ)..2, f₂ x ≤ (Real.pi ^ 2 + 32) * dyadic k ^ (3 / 2 : ℝ) :=
    integral_riemannFunc_diff_sq hk_pos (dyadic_le_one k)
  have hdy : dyadic (k + 1) ^ (3 / 2 : ℝ) ≤ dyadic k ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (dyadic_pos (k + 1)).le (by rw [dyadic_succ]; linarith) (by norm_num)
  have hpow : (2 : ℝ) ^ (2 * k) * dyadic k ^ (3 / 2 : ℝ) = dyadic k ^ (-(1 / 2 : ℝ)) := by
    have h2 : (2 : ℝ) ^ (2 * k) * dyadic k ^ (2 : ℝ) = 1 := by
      dsimp only [dyadic]; rw [Real.rpow_two, ← pow_mul, mul_comm 2 k, ← mul_pow]; norm_num
    rw [show dyadic k ^ (3 / 2 : ℝ) = dyadic k ^ (2 : ℝ) * dyadic k ^ (-(1 / 2 : ℝ)) by
      rw [← Real.rpow_add hk_pos]; norm_num, ← mul_assoc, h2, one_mul]
  have h24 : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by rw [mul_add, pow_add]; ring
  calc ∫ x in (0 : ℝ)..2, deriv (steklovDiff k) x ^ 2
      ≤ 2 * (((2 : ℝ) ^ (2 * (k + 1)) * ∫ x in (0 : ℝ)..2, f₁ x) +
          (2 : ℝ) ^ (2 * k) * ∫ x in (0 : ℝ)..2, f₂ x) := hmono
    _ ≤ 2 * (4 * (2 : ℝ) ^ (2 * k) * ((Real.pi ^ 2 + 32) * dyadic k ^ (3 / 2 : ℝ)) +
          (2 : ℝ) ^ (2 * k) * ((Real.pi ^ 2 + 32) * dyadic k ^ (3 / 2 : ℝ))) := by
        rw [h24]
        have h1 : ∫ x in (0 : ℝ)..2, f₁ x ≤ (Real.pi ^ 2 + 32) * dyadic k ^ (3 / 2 : ℝ) :=
          hI1.trans (mul_le_mul_of_nonneg_left hdy (by positivity))
        gcongr
    _ = (10 * (Real.pi ^ 2 + 32)) * dyadic k ^ (-(1 / 2 : ℝ)) := by rw [← hpow]; ring

private lemma integral_rpow_le_of_integral_sq_le {f : ℝ → ℝ} (hf : Continuous f)
    {p M : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hM : 0 < M)
    (hsq : ∫ x in (0 : ℝ)..2, f x ^ 2 ≤ M) :
    ∫ x in (0 : ℝ)..2, |f x| ^ p ≤ 3 * M ^ (p / 2) := by
  let r := p / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by dsimp only [r]; linarith
  have hpt : ∀ x : ℝ, |f x| ^ p ≤ (M ^ r / M) * f x ^ 2 + M ^ r := fun x ↦ by
    rw [show |f x| ^ p = (f x ^ 2) ^ r by
      rw [← sq_abs (f x), ← Real.rpow_natCast |f x| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; dsimp only [r]; ring]
    by_cases hle : f x ^ 2 ≤ M
    · linarith [Real.rpow_le_rpow (sq_nonneg _) hle hr0.le,
        show 0 ≤ (M ^ r / M) * f x ^ 2 by positivity]
    · push Not at hle
      have hrp := Real.rpow_le_self_of_one_le ((one_le_div hM).mpr hle.le) hr1
      rw [show (f x ^ 2) ^ r = (f x ^ 2 / M) ^ r * M ^ r by
        rw [← Real.mul_rpow (div_nonneg (sq_nonneg _) hM.le) hM.le, div_mul_cancel₀ _ hM.ne']]
      have h2 := mul_le_mul_of_nonneg_right hrp (by positivity : 0 ≤ M ^ r)
      linarith [show (0 : ℝ) ≤ M ^ r by positivity,
        h2.trans_eq (by ring : (f x ^ 2 / M) * M ^ r = (M ^ r / M) * f x ^ 2)]
  have hint_sq : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 2 :=
    (hf.pow 2).intervalIntegrable 0 2
  have hmono := intervalIntegral.integral_mono_on (by norm_num)
    ((hf.abs.rpow_const fun _ ↦ Or.inr (by positivity)).intervalIntegrable 0 2)
    ((hint_sq.const_mul _).add intervalIntegrable_const) fun x _ ↦ hpt x
  rw [intervalIntegral.integral_add (hint_sq.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    at hmono
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ M ^ r / M)
  rw [div_mul_cancel₀ _ hM.ne'] at hmul; linarith

private lemma rpow_integral_abs_le {f : ℝ → ℝ} (hf : Continuous f) {p a b : ℝ}
    (hp : 1 < p) (hab : a < b) :
    (∫ t in a..b, |f t|) ^ p ≤ (b - a) ^ (p - 1) * ∫ t in a..b, |f t| ^ p := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let I : ℝ := ∫ t in a..b, |f t| ^ p
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity
  have hint1 : IntervalIntegrable (fun t ↦ |f t|) volume a b := hf.abs.intervalIntegrable a b
  have hintp : IntervalIntegrable (fun t ↦ |f t| ^ p) volume a b :=
    (hf.abs.rpow_const fun _ ↦ Or.inr (by positivity)).intervalIntegrable a b
  have heps : ∀ ε : ℝ, 0 < ε → ∫ t in a..b, |f t| ≤ (b - a) * (I / (b - a) + ε) ^ (1 / p) := by
    intro ε hε
    let B : ℝ := (I / (b - a) + ε) ^ (1 / p)
    have hB0 : 0 < B := Real.rpow_pos_of_pos (by positivity) _
    have hBp : B ^ p = I / (b - a) + ε := by
      dsimp only [B]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith),
        Real.rpow_one]
    have hpt : ∀ t : ℝ, |f t| ≤ (B ^ (1 - p) / p) * |f t| ^ p + (1 - 1 / p) * B := fun t ↦ by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (one_div_nonneg.mpr (by positivity))
        (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp.le))
        (Real.rpow_nonneg (div_nonneg (abs_nonneg (f t)) hB0.le) p) (by norm_num : (0 : ℝ) ≤ 1)
        (by ring : 1 / p + (1 - 1 / p) = 1)
      rw [Real.one_rpow, mul_one, ← Real.rpow_mul (div_nonneg (abs_nonneg _) hB0.le),
        mul_one_div_cancel (by linarith), Real.rpow_one, mul_one] at hgm
      have hmul := mul_le_mul_of_nonneg_right hgm hB0.le
      rw [div_mul_cancel₀ _ hB0.ne'] at hmul; refine hmul.trans_eq ?_
      rw [Real.div_rpow (abs_nonneg _) hB0.le, Real.rpow_sub hB0, Real.rpow_one]; ring
    have hmono := intervalIntegral.integral_mono_on hab.le hint1
      ((hintp.const_mul _).add intervalIntegrable_const) fun t _ ↦ hpt t
    rw [intervalIntegral.integral_add (hintp.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hIB : I ≤ (b - a) * B ^ p := by
      rw [hBp]; linarith [mul_pos hba hε,
        show (b - a) * (I / (b - a) + ε) = I + (b - a) * ε by field_simp [hba.ne']]
    calc ∫ t in a..b, |f t| ≤ B ^ (1 - p) / p * I + (b - a) * ((1 - 1 / p) * B) := hmono
      _ ≤ B ^ (1 - p) / p * ((b - a) * B ^ p) + (b - a) * ((1 - 1 / p) * B) := by gcongr
      _ = (b - a) * B := by
        rw [show B ^ (1 - p) / p * ((b - a) * B ^ p) = (b - a) / p * (B ^ (1 - p) * B ^ p) by ring,
          ← Real.rpow_add hB0, sub_add_cancel, Real.rpow_one]; ring
  have htend : Tendsto (fun ε : ℝ ↦ (b - a) * (I / (b - a) + ε) ^ (1 / p)) (𝓝[>] 0)
      (𝓝 ((b - a) * (I / (b - a) + 0) ^ (1 / p))) :=
    tendsto_const_nhds.mul (((tendsto_const_nhds.add tendsto_id).rpow_const
      (Or.inr (by positivity))).mono_left nhdsWithin_le_nhds)
  have hlim : ∫ t in a..b, |f t| ≤ (b - a) * (I / (b - a)) ^ (1 / p) := by
    rw [add_zero] at htend; exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall heps)
  have hpow := Real.rpow_le_rpow (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ abs_nonneg _)
    hlim (by positivity : 0 ≤ p)
  rw [Real.mul_rpow hba.le (by positivity), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel (by linarith), Real.rpow_one] at hpow
  refine hpow.trans_eq ?_; rw [Real.rpow_sub hba, Real.rpow_one]
  change (b - a) ^ p * (I / (b - a)) = (b - a) ^ p / (b - a) * I; field_simp [hba.ne']

private lemma inv_mul_integral_abs_rpow_le {φ : ℝ → ℝ} (hφ : Continuous φ) {p c d : ℝ}
    (hp : 1 < p) (hcd : c < d) :
    ((d - c)⁻¹ * ∫ t in c..d, |φ t|) ^ p ≤ (d - c)⁻¹ * ∫ t in c..d, |φ t| ^ p := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  rw [Real.mul_rpow (inv_nonneg.mpr hdc.le)
    (intervalIntegral.integral_nonneg hcd.le fun _ _ ↦ abs_nonneg _)]
  calc ((d - c)⁻¹) ^ p * (∫ t in c..d, |φ t|) ^ p
      ≤ ((d - c)⁻¹) ^ p * ((d - c) ^ (p - 1) * ∫ t in c..d, |φ t| ^ p) := by
        gcongr; exact rpow_integral_abs_le hφ hp hcd
    _ = (d - c)⁻¹ * ∫ t in c..d, |φ t| ^ p := by
        rw [← mul_assoc, Real.inv_rpow hdc.le, ← Real.rpow_neg hdc.le, ← Real.rpow_add hdc,
          show -p + (p - 1) = -1 by ring, Real.rpow_neg_one]

private lemma rpow_sum_four_le {a b c d p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0 ≤ p) : (a + b + c + d) ^ p ≤ 4 ^ p * (a ^ p + b ^ p + c ^ p + d ^ p) := by
  have h2 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := fun x y hx hy ↦ by
    have hm : max x y ^ p ≤ x ^ p + y ^ p := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg hx p]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg hy p]
    calc (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (add_nonneg hx hy)
          (by linarith [le_max_left x y, le_max_right x y]) hp
      _ = 2 ^ p * max x y ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
      _ ≤ 2 ^ p * (x ^ p + y ^ p) := mul_le_mul_of_nonneg_left hm (by positivity)
  have h4p : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  calc (a + b + c + d) ^ p = ((a + b) + (c + d)) ^ p := by ring_nf
    _ ≤ 2 ^ p * ((a + b) ^ p + (c + d) ^ p) := h2 _ _ (add_nonneg ha hb) (add_nonneg hc hd)
    _ ≤ 2 ^ p * (2 ^ p * (a ^ p + b ^ p) + 2 ^ p * (c ^ p + d ^ p)) := by
        have := h2 a b ha hb; have := h2 c d hc hd; gcongr
    _ = 4 ^ p * (a ^ p + b ^ p + c ^ p + d ^ p) := by rw [h4p]; ring

private lemma abs_val_le_avg_add_deriv {g g' : ℝ → ℝ} (hg' : Continuous g')
    (hderiv : ∀ t, HasDerivAt g (g' t) t) {x y z : ℝ} (hxy : x < y) (hz : z ∈ Icc x y) :
    |g z| ≤ ((y - x)⁻¹ * ∫ s in x..y, |g s|) + ∫ s in x..y, |g' s| := by
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hpt : ∀ s ∈ Icc x y, |g z| ≤ |g s| + ∫ t in x..y, |g' t| := fun s hs ↦ by
    have habs : |g z - g s| ≤ ∫ t in x..y, |g' t| := by
      rw [(intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hg'.intervalIntegrable _ _)).symm]
      rcases le_total s z with hsz | hzs
      · exact (intervalIntegral.abs_integral_le_integral_abs hsz).trans
          (intervalIntegral_mono_sub hg'.abs (fun _ ↦ abs_nonneg _) hs.1 hsz hz.2)
      · rw [intervalIntegral.integral_symm, abs_neg]
        exact (intervalIntegral.abs_integral_le_integral_abs hzs).trans
          (intervalIntegral_mono_sub hg'.abs (fun _ ↦ abs_nonneg _) hz.1 hzs hs.2)
    have htri := abs_add_le (g z - g s) (g s); rw [sub_add_cancel] at htri; linarith
  have hint := intervalIntegral.integral_mono_on hxy.le
    (intervalIntegrable_const : IntervalIntegrable _ volume x y)
    ((hg_cont.abs.add continuous_const).intervalIntegrable (μ := volume) x y) hpt
  change ∫ u in x..y, |g z| ≤ ∫ u in x..y, (|g u| + ∫ t in x..y, |g' t|) at hint
  rw [intervalIntegral.integral_add (hg_cont.abs.intervalIntegrable x y) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    at hint
  have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hyx.le)
  rw [← mul_assoc, inv_mul_cancel₀ hyx.ne', one_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hyx.ne', one_mul] at hmul; exact hmul

private lemma c1_osc_rpow_le {g g' : ℝ → ℝ} (hg' : Continuous g')
    (hderiv : ∀ t, HasDerivAt g (g' t) t) {p h a b : ℝ} (hp : 1 < p) (hh : 0 < h) (hab : a ≤ b) :
    |g b - g a| ^ p ≤ (h ^ (p - 1) * ∫ t in a..b, |g' t| ^ p) + 4 ^ p *
      (((2 / h) * ∫ t in a..b, |g t| ^ p) + (h / 2) ^ (p - 1) * ∫ t in a..b, |g' t| ^ p) := by
  have hp_pos : 0 < p := by linarith
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hnn_g : 0 ≤ ∫ t in a..b, |g t| ^ p :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hnn_g' : 0 ≤ ∫ t in a..b, |g' t| ^ p :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  by_cases hle : b - a ≤ h
  · have hs : |g b - g a| ^ p ≤ h ^ (p - 1) * ∫ t in a..b, |g' t| ^ p := by
      rcases hab.eq_or_lt with rfl | hlt
      · simp [Real.zero_rpow hp_pos.ne']
      · have habs := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
          (hg'.intervalIntegrable (μ := volume) a b)).symm ▸
          intervalIntegral.abs_integral_le_integral_abs hlt.le
        calc |g b - g a| ^ p ≤ (∫ t in a..b, |g' t|) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le
          _ ≤ (b - a) ^ (p - 1) * ∫ t in a..b, |g' t| ^ p := rpow_integral_abs_le hg' hp hlt
          _ ≤ h ^ (p - 1) * ∫ t in a..b, |g' t| ^ p := by
              have hba : 0 ≤ b - a := sub_nonneg.mpr hlt.le
              have hp1 : 0 ≤ p - 1 := by linarith
              gcongr
    have hnn_L : 0 ≤ 4 ^ p * (((2 / h) * ∫ t in a..b, |g t| ^ p) +
        (h / 2) ^ (p - 1) * ∫ t in a..b, |g' t| ^ p) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) p) (add_nonneg
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / h) hnn_g)
        (mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ h / 2) (p - 1)) hnn_g'))
    linarith
  · push Not at hle; let δ := h / 2; have hδ : 0 < δ := by positivity
    have ha1 : a < a + δ := lt_add_of_pos_right a hδ
    have hb1 : b - δ < b := sub_lt_self b hδ
    have hmid : a + δ ≤ b - δ := by dsimp only [δ]; linarith
    have hL := abs_val_le_avg_add_deriv hg' hderiv ha1 ⟨le_rfl, ha1.le⟩
    have hR := abs_val_le_avg_add_deriv hg' hderiv hb1 ⟨hb1.le, le_rfl⟩
    rw [add_sub_cancel_left] at hL; rw [sub_sub_cancel] at hR
    have hpow1 := Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub (g b) (g a)).trans (add_le_add hR hL)) hp_pos.le
    rw [← add_assoc] at hpow1
    have h4p := rpow_sum_four_le
      (a := δ⁻¹ * ∫ s in (b - δ)..b, |g s|) (b := ∫ s in (b - δ)..b, |g' s|)
      (c := δ⁻¹ * ∫ s in a..(a + δ), |g s|) (d := ∫ s in a..(a + δ), |g' s|)
      (mul_nonneg (inv_nonneg.mpr hδ.le)
        (intervalIntegral.integral_nonneg (μ := volume) hb1.le fun s _ ↦ abs_nonneg (g s)))
      (intervalIntegral.integral_nonneg (μ := volume) hb1.le fun s _ ↦ abs_nonneg (g' s))
      (mul_nonneg (inv_nonneg.mpr hδ.le)
        (intervalIntegral.integral_nonneg (μ := volume) ha1.le fun s _ ↦ abs_nonneg (g s)))
      (intervalIntegral.integral_nonneg (μ := volume) ha1.le fun s _ ↦ abs_nonneg (g' s)) hp_pos.le
    have h1 := inv_mul_integral_abs_rpow_le hg_cont hp hb1; rw [sub_sub_cancel] at h1
    have h2 := inv_mul_integral_abs_rpow_le hg_cont hp ha1; rw [add_sub_cancel_left] at h2
    have h3 := (rpow_integral_abs_le hg' hp hb1).trans_eq (by rw [sub_sub_cancel])
    have h4 := (rpow_integral_abs_le hg' hp ha1).trans_eq (by rw [add_sub_cancel_left])
    have hcomb : ∀ (φ : ℝ → ℝ), Continuous φ → (∀ y, 0 ≤ φ y) →
        (∫ y in a..(a + δ), φ y) + ∫ y in (b - δ)..b, φ y ≤ ∫ y in a..b, φ y := fun φ hφ hφ0 ↦ by
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hφ.intervalIntegrable (μ := volume) a (a + δ))
        (hφ.intervalIntegrable (μ := volume) (a + δ) b)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hφ.intervalIntegrable (μ := volume) (a + δ) (b - δ))
        (hφ.intervalIntegrable (μ := volume) (b - δ) b)
      linarith [intervalIntegral.integral_nonneg (f := φ) (μ := volume) hmid fun y _ ↦ hφ0 y]
    have hcg := hcomb (fun y ↦ |g y| ^ p)
      (hg_cont.abs.rpow_const fun _ ↦ Or.inr hp_pos.le) fun _ ↦ by positivity
    have hcg' := hcomb (fun y ↦ |g' y| ^ p)
      (hg'.abs.rpow_const fun _ ↦ Or.inr hp_pos.le) fun _ ↦ by positivity
    have hδ_inv : δ⁻¹ = 2 / h := by dsimp [δ]; rw [inv_div]
    have hg_tot : (δ⁻¹ * ∫ t in (b - δ)..b, |g t| ^ p) +
        δ⁻¹ * ∫ s in a..(a + δ), |g s| ^ p ≤ (2 / h) * ∫ t in a..b, |g t| ^ p := by
      rw [← mul_add, add_comm, ← hδ_inv]; exact mul_le_mul_of_nonneg_left hcg (inv_nonneg.mpr hδ.le)
    have hg'_tot : (δ ^ (p - 1) * ∫ t in (b - δ)..b, |g' t| ^ p) +
        δ ^ (p - 1) * ∫ s in a..(a + δ), |g' s| ^ p ≤
        (h / 2) ^ (p - 1) * ∫ t in a..b, |g' t| ^ p := by
      rw [← mul_add, add_comm]; exact mul_le_mul_of_nonneg_left hcg' (by positivity)
    have hsum4 : (δ⁻¹ * ∫ s in (b - δ)..b, |g s|) ^ p + (∫ s in (b - δ)..b, |g' s|) ^ p +
        (δ⁻¹ * ∫ s in a..(a + δ), |g s|) ^ p + (∫ s in a..(a + δ), |g' s|) ^ p ≤
        ((2 / h) * ∫ t in a..b, |g t| ^ p) + (h / 2) ^ (p - 1) * ∫ t in a..b, |g' t| ^ p := by
      linarith
    have hL_bd : |g b - g a| ^ p ≤ 4 ^ p * (((2 / h) * ∫ t in a..b, |g t| ^ p) +
          (h / 2) ^ (p - 1) * ∫ t in a..b, |g' t| ^ p) :=
      hpow1.trans (h4p.trans (mul_le_mul_of_nonneg_left hsum4 (by positivity)))
    have hnn_S : 0 ≤ h ^ (p - 1) * ∫ t in a..b, |g' t| ^ p := mul_nonneg (by positivity) hnn_g'
    linarith

private lemma pVariationSeminorm_steklovDiff_le {p : ℝ} (hp1 : 4 / 3 < p) (hp2 : p ≤ 2) :
    ∃ (C r : ℝ), 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ k : ℕ, HasFinitePVariationOn p (steklovDiff k) (Icc 0 2) ∧
        pVariationSeminorm p (steklovDiff k) (Icc 0 2) ≤ C * r ^ k := by
  have hp_gt1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  let C₀ := Real.pi ^ 2 + 32
  let A₁ := 3 * (C₀ / 4) ^ (p / 2); let A₂ := 3 * (10 * C₀) ^ (p / 2)
  let B := 2 * 4 ^ p * (2 * A₁ + A₂) + A₂; have hB0 : 0 ≤ B := by positivity
  let C := B ^ (1 / p); let r := (1 / 2 : ℝ) ^ ((3 * p - 4) / (4 * p))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos (by linarith) (by positivity))
  refine ⟨C, r, by positivity, hr_pos.le, hr_lt, fun k ↦ ?_⟩
  let g := steklovDiff k; let g' := deriv g; let h := dyadic k; have hh_pos : 0 < h := dyadic_pos k
  have hLp_g : ∫ x in (0 : ℝ)..2, |g x| ^ p ≤ A₁ * h ^ (3 * p / 4) := by
    refine (integral_rpow_le_of_integral_sq_le (continuous_steklovDiff k) hp_gt1.le hp2
      (by positivity) (integral_steklovDiff_sq_le k)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh_pos.le]
    dsimp only [A₁, C₀]; ring_nf
  have hLp_g' : ∫ x in (0 : ℝ)..2, |g' x| ^ p ≤ A₂ * h ^ (-p / 4) := by
    refine (integral_rpow_le_of_integral_sq_le (continuous_deriv_steklovDiff k) hp_gt1.le hp2
      (by positivity) (integral_deriv_steklovDiff_sq_le k)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh_pos.le]
    dsimp only [A₂, C₀]; ring_nf
  have hchain : ∀ (m : ℕ) (u : ℕ → ℝ), MonotoneOn u (Iic m) → (∀ i ≤ m, u i ∈ Icc (0 : ℝ) 2) →
      ∑ i ∈ Finset.range m, dist (g (u (i + 1))) (g (u i)) ^ p ≤ (C * r ^ k) ^ p := by
    intro m u hu hus; simp_rw [Real.dist_eq]
    have htele : ∀ (φ : ℝ → ℝ), Continuous φ → (∀ t, 0 ≤ φ t) →
        ∑ i ∈ Finset.range m, ∫ t in (u i)..(u (i + 1)), φ t ≤ ∫ t in (0 : ℝ)..2, φ t := by
      intro φ hφ hφ0
      rw [intervalIntegral.sum_integral_adjacent_intervals
        fun i _ ↦ hφ.intervalIntegrable (u i) (u (i + 1))]
      exact intervalIntegral_mono_sub hφ hφ0 (hus 0 (Nat.zero_le m)).1
        (hu (Nat.zero_le m) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le m)) (hus m le_rfl).2
    have hsum_bd : ∑ i ∈ Finset.range m, |g (u (i + 1)) - g (u i)| ^ p ≤
        (h ^ (p - 1) + 4 ^ p * (h / 2) ^ (p - 1)) * (A₂ * h ^ (-p / 4)) +
          4 ^ p * ((2 / h) * (A₁ * h ^ (3 * p / 4))) := by
      calc ∑ i ∈ Finset.range m, |g (u (i + 1)) - g (u i)| ^ p
          ≤ ∑ i ∈ Finset.range m, ((h ^ (p - 1) * ∫ t in (u i)..(u (i + 1)), |g' t| ^ p) +
              4 ^ p * (((2 / h) * ∫ t in (u i)..(u (i + 1)), |g t| ^ p) +
                (h / 2) ^ (p - 1) * ∫ t in (u i)..(u (i + 1)), |g' t| ^ p)) :=
            Finset.sum_le_sum fun i hi ↦ c1_osc_rpow_le (continuous_deriv_steklovDiff k)
              (hasDerivAt_steklovDiff k) hp_gt1 hh_pos (hu (Finset.mem_range.mp hi).le
                (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) (Nat.le_succ i))
        _ = (∑ i ∈ Finset.range m, h ^ (p - 1) * ∫ t in (u i)..(u (i + 1)), |g' t| ^ p) +
              ((∑ i ∈ Finset.range m, 4 ^ p * ((2 / h) * ∫ t in (u i)..(u (i + 1)), |g t| ^ p)) +
              (∑ i ∈ Finset.range m, 4 ^ p * ((h / 2) ^ (p - 1) *
                ∫ t in (u i)..(u (i + 1)), |g' t| ^ p))) := by
            simp only [mul_add, Finset.sum_add_distrib]
        _ = (h ^ (p - 1) + 4 ^ p * (h / 2) ^ (p - 1)) *
              (∑ i ∈ Finset.range m, ∫ t in (u i)..(u (i + 1)), |g' t| ^ p) +
              4 ^ p * ((2 / h) * ∑ i ∈ Finset.range m, ∫ t in (u i)..(u (i + 1)), |g t| ^ p) := by
            simp only [← mul_assoc, ← Finset.mul_sum]; ring
        _ ≤ _ := by
            gcongr
            · exact (htele (fun t ↦ |g' t| ^ p) ((continuous_deriv_steklovDiff k).abs.rpow_const
                fun _ ↦ Or.inr hp_pos.le) fun _ ↦ by positivity).trans hLp_g'
            · exact (htele (fun t ↦ |g t| ^ p) ((continuous_steklovDiff k).abs.rpow_const
                fun _ ↦ Or.inr hp_pos.le) fun _ ↦ by positivity).trans hLp_g
    have hpow_g : (2 / h) * (A₁ * h ^ (3 * p / 4)) = 2 * A₁ * h ^ ((3 * p - 4) / 4) := by
      rw [show (2 / h) * (A₁ * h ^ (3 * p / 4)) = 2 * A₁ * (h ^ (-1 : ℝ) * h ^ (3 * p / 4)) by
          rw [Real.rpow_neg_one]; ring, ← Real.rpow_add hh_pos]; congr 2; ring
    have hpow_g' : h ^ (p - 1) * (A₂ * h ^ (-p / 4)) = A₂ * h ^ ((3 * p - 4) / 4) := by
      rw [show h ^ (p - 1) * (A₂ * h ^ (-p / 4)) = A₂ * (h ^ (p - 1) * h ^ (-p / 4)) by ring,
        ← Real.rpow_add hh_pos]; congr 2; ring
    have hhalf : (h / 2) ^ (p - 1) ≤ h ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hpow_rk : h ^ ((3 * p - 4) / 4) = (r ^ k) ^ p := by
      dsimp only [h, dyadic, r]
      rw [← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((3 * p - 4) / (4 * p))) k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; field_simp
    have hB_pow : (C * r ^ k) ^ p = B * h ^ ((3 * p - 4) / 4) := by
      rw [Real.mul_rpow (by positivity) (pow_nonneg hr_pos.le k), ← Real.rpow_mul hB0,
        one_div_mul_cancel hp_pos.ne', Real.rpow_one, ← hpow_rk]
    calc ∑ i ∈ Finset.range m, |g (u (i + 1)) - g (u i)| ^ p
        ≤ (h ^ (p - 1) + 4 ^ p * h ^ (p - 1)) * (A₂ * h ^ (-p / 4)) +
            4 ^ p * (2 * A₁ * h ^ ((3 * p - 4) / 4)) := by
          refine hsum_bd.trans ?_; rw [hpow_g]; gcongr
      _ = ((1 + 4 ^ p) * A₂ + 4 ^ p * (2 * A₁)) * h ^ ((3 * p - 4) / 4) := by
          rw [add_mul, mul_assoc (4 ^ p), hpow_g']; ring
      _ ≤ B * h ^ ((3 * p - 4) / 4) := by
          have h4A : 0 ≤ 4 ^ p * (2 * A₁ + A₂) := by positivity
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [B]; nlinarith
      _ = (C * r ^ k) ^ p := hB_pow.symm
  exact ⟨hasFinitePVariationOn_of_sum_dist_rpow_le hp_pos hchain,
    pVariationSeminorm_le_of_sum_dist_rpow_le hp_pos (by positivity) hchain⟩

private lemma hasFinitePVariationOn_steklov_zero {p : ℝ} (hp : 1 ≤ p) :
    HasFinitePVariationOn p (steklov 0) (Icc 0 2) := by
  have hlip : LipschitzWith 4 (steklov 0) :=
    lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_steklov 0 x).differentiableAt)
      fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hasDerivAt_steklov 0 x).deriv]
        simp only [pow_zero, one_mul, dyadic, NNReal.coe_ofNat]
        linarith [abs_sub (riemannFunc (x + 1)) (riemannFunc x),
          abs_riemannFunc_le_two (x + 1), abs_riemannFunc_le_two x]
  exact (hlip.hasFinitePVariationOn_comp zero_le_one
    ((hasFinitePVariationOn_one_iff id (Icc 0 2)).mpr (BoundedVariationOn.id_Icc 0 2))).of_le
    zero_lt_one hp

private lemma tendsto_steklov (x : ℝ) :
    Tendsto (fun k ↦ steklov k x) atTop (𝓝 (riemannFunc x)) := by
  obtain ⟨C, hC⟩ := riemannFunc_holderWith
  have hbound : ∀ k : ℕ, |steklov k x - riemannFunc x| ≤
      (C : ℝ) * dyadic k ^ (1 / 2 : ℝ) := fun k ↦ by
    have hk_pos : 0 < dyadic k := dyadic_pos k
    have hc : Continuous fun u : ℝ ↦ riemannFunc (x + u) :=
      riemannFunc_continuous.comp (continuous_const.add continuous_id)
    have hdiff : steklov k x - riemannFunc x =
        (2 : ℝ) ^ k * ∫ u in (0 : ℝ)..dyadic k, (riemannFunc (x + u) - riemannFunc x) := by
      rw [steklov_eq_integral_add, intervalIntegral.integral_sub (hc.intervalIntegrable 0 _)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub,
        ← mul_assoc]
      congr 1; dsimp only [dyadic]; rw [← mul_pow]; norm_num
    rw [hdiff, abs_mul, abs_of_pos (by positivity)]
    have hint : |∫ u in (0 : ℝ)..dyadic k, (riemannFunc (x + u) - riemannFunc x)| ≤
        ∫ u in (0 : ℝ)..dyadic k, (C : ℝ) * dyadic k ^ (1 / 2 : ℝ) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hk_pos.le).trans
        (intervalIntegral.integral_mono_on hk_pos.le
          ((hc.sub continuous_const).abs.intervalIntegrable 0 _) intervalIntegrable_const
          fun u hu ↦ ?_)
      have hdist := hC.dist_le (x + u) x
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left,
        show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num] at hdist
      exact hdist.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
        (by rw [abs_of_nonneg hu.1]; exact hu.2) (by norm_num)) C.coe_nonneg)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
    dsimp only [dyadic]; rw [← mul_assoc, ← mul_pow]; norm_num
  have htend : Tendsto (fun k : ℕ ↦ (C : ℝ) * dyadic k ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num) : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1)
    rw [show (fun k : ℕ ↦ (C : ℝ) * dyadic k ^ (1 / 2 : ℝ)) =
        fun k : ℕ ↦ (C : ℝ) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ k by
      ext k; dsimp only [dyadic]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
      congr 2; ring]
    simpa using tendsto_const_nhds.mul hpow
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend)

/-- Riemann's function has finite `p`-variation on `[0, 2]` for every `p > 4 / 3`. -/
theorem hasFinitePVariationOn_riemannFunc_of_gt {p : ℝ} (hp : 4 / 3 < p) :
    HasFinitePVariationOn p riemannFunc (Icc 0 2) := by
  have h2 : HasFinitePVariationOn 2 riemannFunc (Icc 0 2) := by
    obtain ⟨C, hC⟩ := riemannFunc_holderWith
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div_one_div] using
      (hC.holderOnWith (Icc 0 2)).hasFinitePVariationOn_Icc (r := (1 / 2 : ℝ≥0)) (by norm_num)
  rcases le_or_gt p 2 with hp2 | hp2
  · have hp1 : 1 ≤ p := by linarith
    have hp0 : 0 < p := by linarith
    obtain ⟨C, r, hC0, hr0, hr1, hdiff⟩ := pVariationSeminorm_steklovDiff_le hp hp2
    let M : ℝ := pVariationSeminorm p (steklov 0) (Icc 0 2) + C / (1 - r)
    have hSN : ∀ N : ℕ, HasFinitePVariationOn p (steklov N) (Icc 0 2) ∧
        pVariationSeminorm p (steklov N) (Icc 0 2) ≤
          pVariationSeminorm p (steklov 0) (Icc 0 2) + ∑ k ∈ Finset.range N, C * r ^ k := by
      intro N; induction N with
      | zero => exact ⟨hasFinitePVariationOn_steklov_zero hp1, by simp⟩
      | succ N ih =>
        rw [show steklov (N + 1) = steklov N + steklovDiff N by ext x; simp [steklovDiff]]
        refine ⟨ih.1.add (hdiff N).1 hp1, ?_⟩
        calc pVariationSeminorm p (steklov N + steklovDiff N) (Icc 0 2)
            ≤ pVariationSeminorm p (steklov N) (Icc 0 2) +
                pVariationSeminorm p (steklovDiff N) (Icc 0 2) :=
              pVariationSeminorm_add_le hp1 ih.1 (hdiff N).1
          _ ≤ (pVariationSeminorm p (steklov 0) (Icc 0 2) +
                ∑ k ∈ Finset.range N, C * r ^ k) + C * r ^ N := add_le_add ih.2 (hdiff N).2
          _ = pVariationSeminorm p (steklov 0) (Icc 0 2) +
                ∑ k ∈ Finset.range (N + 1), C * r ^ k := by rw [Finset.sum_range_succ, add_assoc]
    have hev : ∀ N : ℕ, ePVariationOn p (steklov N) (Icc 0 2) ≤ ENNReal.ofReal (M ^ p) := fun N ↦ by
      have hgeom : ∑ k ∈ Finset.range N, C * r ^ k ≤ C / (1 - r) := by
        rw [← Finset.mul_sum, div_eq_mul_one_div, one_div, ← tsum_geometric_of_lt_one hr0 hr1]
        exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum
          (Finset.range N) fun k _ ↦ pow_nonneg hr0 k) hC0
      have hpow := Real.rpow_le_rpow (pVariationSeminorm_nonneg _ _ _)
        ((hSN N).2.trans (add_le_add le_rfl hgeom)) hp0.le
      rw [← ofReal_pVariationSeminorm_rpow hp0 (hSN N).1]; exact ENNReal.ofReal_le_ofReal hpow
    exact hasFinitePVariationOn_iff.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ePVariationOn_le_of_tendsto (fun x _ ↦ tendsto_steklov x) (Eventually.of_forall hev)))
  · exact h2.of_le (by norm_num) hp2.le


end Papers.arxiv_2607_03450
