module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.GoldenThompsonInterp

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Bounded Multi-Matrix Golden–Thompson Inequality via Strip Log-Poisson Interpolation

This module proves the bounded multi-matrix Golden–Thompson inequality of
Garg–Lee–Song–Srivastava (2018, Theorem 3.4) at Schatten exponent `p = π / 4` used in
Section 3 (`eq:matrix-gt`) of Oleksii Kachaiev, *"A short operator proof of Hoeffding inequalities
for Markov chains"* (`arXiv:2609.23098v1`).

Starting from the finite-`k` strip log-Poisson interpolation bound
`trace_pow_stripMatrixProd_inv_nat_le` in `GoldenThompsonInterp`, the proof takes the limit
`k → ∞` on both sides via dominated convergence and the boundary phase change of variables
`φ = gtAngle y` to obtain the unscaled and `d ^ (1 - π / 4)`-scaled multi-matrix
Golden–Thompson inequalities.

## Main declarations

* `bounded_multi_matrix_golden_thompson`: unscaled bounded multi-matrix Golden–Thompson
  inequality at Schatten exponent `p = π / 4`.
* `bounded_multi_matrix_golden_thompson_scaled`: `d ^ (1 - π / 4)`-scaled bounded multi-matrix
  Golden–Thompson inequality (`\label{eq:matrix-gt}` in `arXiv:2609.23098v1`).

## Source correspondence

* Section 3, Matrix Golden–Thompson inequality (`main.tex`,
  lines 678–688): `bounded_multi_matrix_golden_thompson`,
  `bounded_multi_matrix_golden_thompson_scaled`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open Complex Complex.HadamardThreeLines Filter MeasureTheory Set Topology
open scoped ENNReal Interval Matrix Real
open scoped Matrix.Norms.L2Operator

private abbrev CMat (d : Type*) := Matrix d d ℂ

/-- First-order expansion of `NormedSpace.exp (c • X)` with explicit quadratic remainder bound. -/
private lemma norm_exp_sub_one_sub_smul_le {α : Type*} [NormedRing α] [NormOneClass α]
    [NormedAlgebra ℂ α] [CompleteSpace α] (c : ℂ) (X : α) (hc : ‖c‖ * ‖X‖ ≤ 1) :
    ‖NormedSpace.exp (c • X) - (1 + c • X)‖ ≤ ‖c‖ ^ 2 * ‖X‖ ^ 2 * Real.exp 1 := by
  have htail := (hasSum_nat_add_iff' 2).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • X))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one, zero_add] at htail
  have htail_norm : Summable fun m : ℕ ↦ ‖(Nat.factorial (m + 2) : ℂ)⁻¹ • (c • X) ^ (m + 2)‖ :=
    (summable_nat_add_iff 2).2 (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (c • X))
  have hmaj : Summable fun m : ℕ ↦ ‖c‖ ^ 2 * ‖X‖ ^ 2 * (1 ^ m / (Nat.factorial m : ℝ)) :=
    (Real.summable_pow_div_factorial 1).mul_left _
  rw [← htail.tsum_eq]
  refine (norm_tsum_le_tsum_norm htail_norm).trans
    ((Summable.tsum_le_tsum (fun m ↦ ?_) htail_norm hmaj).trans_eq ?_)
  · rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow_le : ‖(c • X) ^ (m + 2)‖ ≤ ‖c‖ ^ 2 * ‖X‖ ^ 2 * 1 ^ m := by
      calc ‖(c • X) ^ (m + 2)‖ ≤ (‖c‖ * ‖X‖) ^ 2 * (‖c‖ * ‖X‖) ^ m := by
            rw [← pow_add, ← norm_smul]
            exact (norm_pow_le (c • X) (m + 2)).trans_eq (by rw [add_comm])
        _ ≤ (‖c‖ * ‖X‖) ^ 2 * 1 ^ m := by gcongr
        _ = ‖c‖ ^ 2 * ‖X‖ ^ 2 * 1 ^ m := by ring
    have hfac : (Nat.factorial m : ℝ) ≤ (Nat.factorial (m + 2) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    calc (Nat.factorial (m + 2) : ℝ)⁻¹ * ‖(c • X) ^ (m + 2)‖
        ≤ (Nat.factorial m : ℝ)⁻¹ * (‖c‖ ^ 2 * ‖X‖ ^ 2 * 1 ^ m) :=
          mul_le_mul (inv_anti₀ (by positivity) hfac) hpow_le (norm_nonneg _) (by positivity)
      _ = ‖c‖ ^ 2 * ‖X‖ ^ 2 * (1 ^ m / (Nat.factorial m : ℝ)) := by ring
  · rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Noncommutative telescoping bound for `(1 + X) ^ k - (1 + Y) ^ k`. -/
private lemma norm_one_add_pow_sub_one_add_pow_le {α : Type*} [NormedRing α] [NormOneClass α]
    (X Y : α) (k : ℕ) :
    ‖(1 + X) ^ k - (1 + Y) ^ k‖ ≤
      (k : ℝ) * ‖X - Y‖ * Real.exp ((k : ℝ) * max ‖X‖ ‖Y‖) := by
  have htel : ∀ m : ℕ, (1 + X) ^ m - (1 + Y) ^ m =
      ∑ j ∈ Finset.range m, (1 + X) ^ j * (X - Y) * (1 + Y) ^ (m - 1 - j) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
        show (1 + X) ^ (m + 1) - (1 + Y) ^ (m + 1) =
          ((1 + X) ^ m - (1 + Y) ^ m) * (1 + Y) + (1 + X) ^ m * (X - Y) by
          rw [pow_succ, pow_succ]; noncomm_ring, ih, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [mul_assoc, ← pow_succ, show m - 1 - j + 1 = m - j by omega]
  rw [htel k]; set M : ℝ := max ‖X‖ ‖Y‖
  have h1X : ‖1 + X‖ ≤ Real.exp M := (norm_add_le 1 X).trans (by
    have := norm_one (α := α); have := le_max_left ‖X‖ ‖Y‖; linarith [Real.add_one_le_exp M])
  have h1Y : ‖1 + Y‖ ≤ Real.exp M := (norm_add_le 1 Y).trans (by
    have := norm_one (α := α); have := le_max_right ‖X‖ ‖Y‖; linarith [Real.add_one_le_exp M])
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range k, ‖(1 + X) ^ j * (X - Y) * (1 + Y) ^ (k - 1 - j)‖
      ≤ ∑ j ∈ Finset.range k, ‖X - Y‖ * Real.exp ((k : ℝ) * M) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_; rw [Finset.mem_range] at hj
        have h2 := (norm_pow_le _ j).trans (pow_le_pow_left₀ (norm_nonneg _) h1X j)
        have h3 := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h1Y (k - 1 - j))
        have hpow_exp : Real.exp M ^ j * Real.exp M ^ (k - 1 - j) ≤ Real.exp ((k : ℝ) * M) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          have hle_k : ((j + (k - 1 - j) : ℕ) : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (by omega : j + (k - 1 - j) ≤ k)
          push_cast at hle_k; nlinarith [le_trans (norm_nonneg X) (le_max_left ‖X‖ ‖Y‖)]
        calc ‖(1 + X) ^ j * (X - Y) * (1 + Y) ^ (k - 1 - j)‖
            ≤ ‖(1 + X) ^ j‖ * ‖X - Y‖ * ‖(1 + Y) ^ (k - 1 - j)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ Real.exp M ^ j * ‖X - Y‖ * Real.exp M ^ (k - 1 - j) :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
                (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = ‖X - Y‖ * (Real.exp M ^ j * Real.exp M ^ (k - 1 - j)) := by ring
          _ ≤ ‖X - Y‖ * Real.exp ((k : ℝ) * M) := mul_le_mul_of_nonneg_left hpow_exp (norm_nonneg _)
    _ = (k : ℝ) * ‖X - Y‖ * Real.exp ((k : ℝ) * M) := by simp [mul_assoc]

/-- Limit of `(1 + (1 / k : ℂ) • B) ^ k` as `k → ∞` in a complex Banach algebra. -/
private lemma tendsto_one_add_inv_smul_pow_exp {α : Type*} [NormedRing α] [NormOneClass α]
    [NormedAlgebra ℂ α] [CompleteSpace α] (B : α) :
    Tendsto (fun k : ℕ ↦ (1 + ((1 / (k : ℝ) : ℝ) : ℂ) • B) ^ k) atTop
      (𝓝 (NormedSpace.exp B)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (Real.tendsto_one_add_div_pow_exp ‖B‖) (ε / 2)
    (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((Summable.tendsto_sum_tsum_nat
    (Real.summable_pow_div_factorial ‖B‖)).eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))
  refine ⟨max N₀ N₁ + 1, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := by omega
  have hbinom : (1 + ((1 / (k : ℝ) : ℝ) : ℂ) • B) ^ k =
      ∑ m ∈ Finset.range (k + 1), (((k.choose m : ℝ) / (k : ℝ) ^ m : ℝ) : ℂ) • B ^ m := by
    rw [add_comm, (Commute.one_right _).add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, smul_pow, ← (Nat.cast_commute (k.choose m) _).eq, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; push_cast; rw [one_div, inv_pow, div_eq_mul_inv]
  have hfact_le : ∀ j ≤ k, k.choose j * j.factorial ≤ k ^ j := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      intro hj; rw [Nat.factorial_succ, ← mul_assoc, Nat.choose_succ_right_eq,
        mul_right_comm, pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) (Nat.sub_le k j)
  have hcoeff_nn (m : ℕ) (hm : m ≤ k) :
      0 ≤ (1 / (Nat.factorial m : ℝ)) - (k.choose m : ℝ) / (k : ℝ) ^ m := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hfact_le m hm
  have hdiff1 : ‖(1 + ((1 / (k : ℝ) : ℝ) : ℂ) • B) ^ k -
      ∑ m ∈ Finset.range (k + 1), ((Nat.factorial m : ℂ)⁻¹ • B ^ m)‖ ≤
      Real.exp ‖B‖ - (1 + ‖B‖ / (k : ℝ)) ^ k := by
    rw [hbinom, ← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_
    have hreal_binom : (1 + ‖B‖ / (k : ℝ)) ^ k =
        ∑ m ∈ Finset.range (k + 1), ((k.choose m : ℝ) / (k : ℝ) ^ m) * ‖B‖ ^ m := by
      rw [add_comm, add_pow]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one, div_pow]; ring
    have hreal_trunc : ∑ m ∈ Finset.range (k + 1),
        (1 / (Nat.factorial m : ℝ)) * ‖B‖ ^ m ≤ Real.exp ‖B‖ := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      simpa [one_div, div_eq_inv_mul] using Summable.sum_le_tsum (Finset.range (k + 1))
        (fun m _ ↦ by positivity) (Real.summable_pow_div_factorial ‖B‖)
    calc ∑ m ∈ Finset.range (k + 1),
          ‖(((k.choose m : ℝ) / (k : ℝ) ^ m : ℝ) : ℂ) • B ^ m - (Nat.factorial m : ℂ)⁻¹ • B ^ m‖
        ≤ ∑ m ∈ Finset.range (k + 1),
            ((1 / (Nat.factorial m : ℝ)) - (k.choose m : ℝ) / (k : ℝ) ^ m) * ‖B‖ ^ m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_; rw [Finset.mem_range] at hm
          rw [show (Nat.factorial m : ℂ)⁻¹ = (((1 / (Nat.factorial m : ℝ) : ℝ) : ℂ)) by simp,
            ← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith [hcoeff_nn m (by omega)]), neg_sub]
          exact mul_le_mul_of_nonneg_left (norm_pow_le B m) (hcoeff_nn m (by omega))
      _ = (∑ m ∈ Finset.range (k + 1), (1 / (Nat.factorial m : ℝ)) * ‖B‖ ^ m) -
            (∑ m ∈ Finset.range (k + 1), ((k.choose m : ℝ) / (k : ℝ) ^ m) * ‖B‖ ^ m) := by
          simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]
      _ ≤ Real.exp ‖B‖ - (1 + ‖B‖ / (k : ℝ)) ^ k := by linarith [hreal_binom, hreal_trunc]
  have hdiff2 : ‖(∑ m ∈ Finset.range (k + 1), ((Nat.factorial m : ℂ)⁻¹ • B ^ m)) -
      NormedSpace.exp B‖ < ε / 2 := by
    have htail := (hasSum_nat_add_iff' (k + 1)).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B)
    have htail_norm : Summable fun m : ℕ ↦
        ‖(Nat.factorial (m + (k + 1)) : ℂ)⁻¹ • B ^ (m + (k + 1))‖ :=
      (summable_nat_add_iff (k + 1)).2 (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) B)
    rw [norm_sub_rev, ← htail.tsum_eq]; refine (norm_tsum_le_tsum_norm htail_norm).trans_lt
      ((Summable.tsum_le_tsum (fun m ↦ ?_) htail_norm
        ((summable_nat_add_iff (k + 1)).2 (Real.summable_pow_div_factorial ‖B‖))).trans_lt ?_)
    · rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le B _) (by positivity)
    · rw [((hasSum_nat_add_iff' (k + 1)).2 (Real.summable_pow_div_factorial ‖B‖).hasSum).tsum_eq]
      have hb := Metric.mem_ball.1 (hN₁ (k + 1) (by omega)); rw [Real.dist_eq, abs_sub_comm] at hb
      linarith [le_abs_self ((∑' m : ℕ, ‖B‖ ^ m / (Nat.factorial m : ℝ)) -
        ∑ m ∈ Finset.range (k + 1), ‖B‖ ^ m / (Nat.factorial m : ℝ))]
  have hd0 := Metric.mem_ball.1 (hN₀ k (by omega))
  rw [Real.dist_eq, abs_sub_comm] at hd0; rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (by linarith [le_abs_self (Real.exp ‖B‖ - (1 + ‖B‖ / (k : ℝ)) ^ k)])

private lemma hasDerivAt_list_prod_at_zero {α : Type*} [NormedRing α] [NormedAlgebra ℝ α]
    (L : List ((ℝ → α) × α)) (hL : ∀ p ∈ L, p.1 0 = 1 ∧ HasDerivAt p.1 p.2 0) :
    (L.map fun p ↦ p.1 0).prod = 1 ∧
      HasDerivAt (fun t : ℝ ↦ (L.map fun p ↦ p.1 t).prod) (L.map Prod.snd).sum 0 := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons p ps ih =>
    obtain ⟨hp1, hpd⟩ := hL p (List.mem_cons_self ..)
    obtain ⟨hps1, hpsd⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hp1, hps1, mul_one, true_and]
    show HasDerivAt (fun t ↦ p.1 t * (List.map (fun q ↦ q.1 t) ps).prod) _ 0
    simpa [hp1, hps1, Pi.mul_def] using hpd.mul hpsd

/-- Derivative of `t ↦ stripMatrixProd H (t : ℂ)` at `t = 0`. -/
private lemma hasDerivAt_stripMatrixProd_real_zero {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {n : ℕ} (H : Fin n → CMat d) :
    stripMatrixProd H 0 = 1 ∧
      HasDerivAt (fun t : ℝ ↦ stripMatrixProd H (t : ℂ))
        ((Real.pi / 4 : ℂ) • ∑ s : Fin n, H s) 0 := by
  have htan0 : stripTan 0 = 0 := by simp [stripTan_def]
  have htan_real : HasDerivAt (fun t : ℝ ↦ stripTan (t : ℂ)) (Real.pi / 4 : ℂ) 0 := by
    have h0 : HasDerivAt stripTan (Real.pi / 4 : ℂ) (Complex.ofRealCLM 0) := by
      simpa using hasDerivAt_stripTan_zero
    simpa using (((h0.hasFDerivAt.restrictScalars ℝ).comp (0 : ℝ)
      Complex.ofRealCLM.hasFDerivAt).hasDerivAt).congr_of_eventuallyEq
      (f₁ := fun t : ℝ ↦ stripTan (t : ℂ)) (Eventually.of_forall fun _ ↦ rfl)
  have htan_lo : (fun t : ℝ ↦ stripTan (t : ℂ) - t • (Real.pi / 4 : ℂ)) =o[𝓝 0]
      (fun t : ℝ ↦ t) := by
    simpa [htan0] using hasDerivAt_iff_isLittleO_nhds_zero.1 htan_real
  let K : ℝ := 1 + ‖(Real.pi / 4 : ℂ)‖
  have htan_bd : ∀ᶠ t : ℝ in 𝓝 0, ‖stripTan (t : ℂ)‖ ≤ K * |t| := by
    filter_upwards [Asymptotics.isLittleO_iff.1 htan_lo zero_lt_one] with t ht
    calc ‖stripTan (t : ℂ)‖ = ‖(stripTan (t : ℂ) - t • (Real.pi / 4 : ℂ)) +
          t • (Real.pi / 4 : ℂ)‖ := by ring_nf
      _ ≤ ‖stripTan (t : ℂ) - t • (Real.pi / 4 : ℂ)‖ + ‖t • (Real.pi / 4 : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ 1 * ‖t‖ + ‖t‖ * ‖(Real.pi / 4 : ℂ)‖ :=
          add_le_add ht (norm_smul_le t (Real.pi / 4 : ℂ))
      _ = K * |t| := by rw [Real.norm_eq_abs]; dsimp [K]; ring
  have hfac (s : Fin n) :
      NormedSpace.exp (stripTan ((0 : ℝ) : ℂ) • H s) = 1 ∧
        HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (stripTan (t : ℂ) • H s))
          ((Real.pi / 4 : ℂ) • H s) 0 := by
    refine ⟨by simp [htan0], ?_⟩
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [Complex.ofReal_zero, htan0, zero_smul, NormedSpace.exp_zero]
    have hlin : (fun t : ℝ ↦ (stripTan (t : ℂ) - t • (Real.pi / 4 : ℂ)) • H s) =o[𝓝 0]
        (fun t : ℝ ↦ t) := by
      rw [Asymptotics.isLittleO_iff] at htan_lo ⊢; intro c hc
      have hden : 0 < ‖H s‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg (H s)) zero_lt_one
      filter_upwards [htan_lo (div_pos hc hden)] with t ht
      calc ‖(stripTan (t : ℂ) - t • (Real.pi / 4 : ℂ)) • H s‖
          ≤ ‖stripTan (t : ℂ) - t • (Real.pi / 4 : ℂ)‖ * ‖H s‖ := norm_smul_le _ _
        _ ≤ (c / (‖H s‖ + 1) * ‖t‖) * ‖H s‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
        _ ≤ c * ‖t‖ := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]
            nlinarith [norm_nonneg (H s), norm_nonneg t, hc]
    have hquad : (fun t : ℝ ↦ NormedSpace.exp (stripTan (t : ℂ) • H s) -
        (1 + stripTan (t : ℂ) • H s)) =o[𝓝 0] (fun t : ℝ ↦ t) := by
      rw [Asymptotics.isLittleO_iff]; intro ε hε
      let M : ℝ := K ^ 2 * ‖H s‖ ^ 2 * Real.exp 1 + 1
      have hball := Metric.ball_mem_nhds (0 : ℝ)
        (lt_min (by positivity : (0 : ℝ) < 1 / (K * ‖H s‖ + 1)) (by positivity : (0 : ℝ) < ε / M))
      filter_upwards [htan_bd, hball] with t htb htm
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at htm
      have hsmul_le : ‖stripTan (t : ℂ)‖ * ‖H s‖ ≤ 1 := by
        have ht1 : |t| ≤ 1 / (K * ‖H s‖ + 1) := htm.le.trans (min_le_left _ _)
        calc ‖stripTan (t : ℂ)‖ * ‖H s‖ ≤ (K * ‖H s‖) * |t| := by nlinarith [htb, norm_nonneg (H s)]
          _ ≤ (K * ‖H s‖ + 1) * (1 / (K * ‖H s‖ + 1)) :=
              mul_le_mul (by linarith) ht1 (abs_nonneg _) (by positivity)
          _ = 1 := mul_one_div_cancel (by positivity)
      calc ‖NormedSpace.exp (stripTan (t : ℂ) • H s) - (1 + stripTan (t : ℂ) • H s)‖
          ≤ ‖stripTan (t : ℂ)‖ ^ 2 * ‖H s‖ ^ 2 * Real.exp 1 :=
            norm_exp_sub_one_sub_smul_le _ _ hsmul_le
        _ ≤ (K ^ 2 * ‖H s‖ ^ 2 * Real.exp 1) * |t| ^ 2 :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((pow_le_pow_left₀ (norm_nonneg _) htb 2).trans_eq (mul_pow K |t| 2))
              (sq_nonneg ‖H s‖)) (Real.exp_pos 1).le).trans_eq (by ring)
        _ = (K ^ 2 * ‖H s‖ ^ 2 * Real.exp 1 * |t|) * |t| := by ring
        _ ≤ (M * (ε / M)) * |t| :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by dsimp [M]; linarith)
              (htm.le.trans (min_le_right _ _)) (abs_nonneg t) (by positivity)) (abs_nonneg t)
        _ = ε * ‖t‖ := by rw [Real.norm_eq_abs, mul_div_cancel₀ _ (by positivity)]
    refine (hquad.add hlin).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [sub_smul, zero_add, smul_assoc]; abel
  let L : List ((ℝ → CMat d) × CMat d) := List.ofFn fun s : Fin n ↦
    (fun t : ℝ ↦ NormedSpace.exp (stripTan (t : ℂ) • H s), (Real.pi / 4 : ℂ) • H s)
  obtain ⟨hL1, hLd⟩ := hasDerivAt_list_prod_at_zero L fun p hp ↦ by
    rw [List.mem_ofFn] at hp; obtain ⟨s, rfl⟩ := hp; exact hfac s
  have hmap_eq : (fun t : ℝ ↦ (L.map fun p ↦ p.1 t).prod) =
      fun t : ℝ ↦ stripMatrixProd H (t : ℂ) := by
    ext t; simp [L, stripMatrixProd_def, List.map_ofFn, Function.comp_def]
  have hsum_eq : (L.map Prod.snd).sum = (Real.pi / 4 : ℂ) • ∑ s : Fin n, H s := by
    simp [L, List.map_ofFn, Function.comp_def, Fin.sum_ofFn, Finset.smul_sum]
  rw [congrFun hmap_eq 0] at hL1; rw [hmap_eq, hsum_eq] at hLd
  exact ⟨by simpa using hL1, hLd⟩

/-- Left-hand-side trace limit: `Tr((M(1/k)ᴴ * M(1/k)) ^ k) → Tr(exp((π / 2) ∑ H t))`. -/
private lemma tendsto_trace_pow_stripMatrixProd_inv_nat {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {n : ℕ} {H : Fin n → CMat d} (hH : ∀ t, (H t).IsHermitian) :
    Tendsto (fun k : ℕ ↦
        (((stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ))ᴴ *
          stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ)) ^ k).trace.re)
      atTop (𝓝 ((NormedSpace.exp ((Real.pi / 2 : ℂ) • ∑ t : Fin n, H t)).trace.re)) := by
  set S : CMat d := ∑ t : Fin n, H t
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (hH t).eq
  set B : CMat d := (Real.pi / 2 : ℂ) • S
  obtain ⟨hM0, hMd⟩ := hasDerivAt_stripMatrixProd_real_zero H
  have hMd_star : HasDerivAt (fun t : ℝ ↦ (stripMatrixProd H (t : ℂ))ᴴ)
      ((Real.pi / 4 : ℂ) • S) 0 := by
    have hlo := hasDerivAt_iff_isLittleO_nhds_zero.1 hMd
    rw [hasDerivAt_iff_isLittleO_nhds_zero]; rw [Asymptotics.isLittleO_iff] at hlo ⊢
    intro c hc; filter_upwards [hlo hc] with t ht
    have hstar_eq : (stripMatrixProd H ((0 + t : ℝ) : ℂ))ᴴ - (stripMatrixProd H ((0 : ℝ) : ℂ))ᴴ -
        t • ((Real.pi / 4 : ℂ) • S) =
        (stripMatrixProd H ((0 + t : ℝ) : ℂ) - stripMatrixProd H ((0 : ℝ) : ℂ) -
          t • ((Real.pi / 4 : ℂ) • S))ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hS_herm.eq,
        star_trivial, RCLike.star_def, map_div₀, Complex.conj_ofReal, map_ofNat]
    rw [hstar_eq, Matrix.l2_opNorm_conjTranspose]; exact ht
  have hF_deriv : HasDerivAt (fun t : ℝ ↦ (stripMatrixProd H (t : ℂ))ᴴ * stripMatrixProd H (t : ℂ))
      B 0 := by
    have hmul := hMd_star.mul hMd
    simp only [Complex.ofReal_zero, hM0, Matrix.conjTranspose_one, one_mul, mul_one] at hmul
    rw [← two_smul ℂ, smul_smul] at hmul; convert hmul using 2; ring
  have hF_lo := hasDerivAt_iff_isLittleO_nhds_zero.1 hF_deriv
  simp only [Complex.ofReal_zero, hM0, Matrix.conjTranspose_one, one_mul] at hF_lo
  have hk_lo := hF_lo.comp_tendsto tendsto_one_div_atTop_nhds_zero_nat
  have hmat_tendsto : Tendsto (fun k : ℕ ↦
      ((stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ))ᴴ *
        stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ)) ^ k) atTop (𝓝 (NormedSpace.exp B)) := by
    have hdiff_zero : Tendsto (fun k : ℕ ↦
        ((stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ))ᴴ *
          stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ)) ^ k -
        (1 + ((1 / (k : ℝ) : ℝ) : ℂ) • B) ^ k) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let δ : ℝ := min 1 (ε / ((‖B‖ + 1) * Real.exp (‖B‖ + 1) + 1))
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
        ((Asymptotics.isLittleO_iff.1 hk_lo) (lt_min zero_lt_one (by positivity) : 0 < δ))
      refine ⟨max K 1, fun k hk ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hk))
      set X_k := (stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ))ᴴ *
        stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ) - 1
      set Y_k := ((1 / (k : ℝ) : ℝ) : ℂ) • B
      have hXY_norm : ‖X_k - Y_k‖ ≤ δ / (k : ℝ) := by
        rw [show X_k - Y_k = (stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ))ᴴ *
            stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ) - 1 - ((1 : ℝ) / (k : ℝ)) • B by
          dsimp [X_k, Y_k] ]
        simpa [δ, Real.norm_eq_abs, abs_of_pos hk_pos, div_eq_mul_inv, mul_comm] using
          hK k (le_trans (le_max_left _ _) hk)
      have hY_norm : ‖Y_k‖ ≤ ‖B‖ / (k : ℝ) := by
        dsimp [Y_k]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
      have hX_norm : ‖X_k‖ ≤ (‖B‖ + 1) / (k : ℝ) := by
        calc ‖X_k‖ = ‖Y_k + (X_k - Y_k)‖ := by abel_nf
          _ ≤ ‖Y_k‖ + ‖X_k - Y_k‖ := norm_add_le _ _
          _ ≤ ‖B‖ / (k : ℝ) + 1 / (k : ℝ) := add_le_add hY_norm
              (hXY_norm.trans (div_le_div_of_nonneg_right (min_le_left _ _) hk_pos.le))
          _ = (‖B‖ + 1) / (k : ℝ) := (add_div _ _ _).symm
      have hkM : (k : ℝ) * max ‖X_k‖ ‖Y_k‖ ≤ ‖B‖ + 1 :=
        (mul_le_mul_of_nonneg_left (max_le hX_norm
          (hY_norm.trans (div_le_div_of_nonneg_right (by linarith) hk_pos.le)))
          hk_pos.le).trans_eq (mul_div_cancel₀ _ hk_pos.ne')
      rw [dist_zero_right, show (stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ))ᴴ *
        stripMatrixProd H ((1 / (k : ℝ) : ℝ) : ℂ) = 1 + X_k by dsimp [X_k]; abel]
      calc ‖(1 + X_k) ^ k - (1 + Y_k) ^ k‖
          ≤ (k : ℝ) * ‖X_k - Y_k‖ * Real.exp ((k : ℝ) * max ‖X_k‖ ‖Y_k‖) :=
            norm_one_add_pow_sub_one_add_pow_le X_k Y_k k
        _ ≤ (k : ℝ) * (δ / (k : ℝ)) * Real.exp (‖B‖ + 1) := by gcongr
        _ = δ * Real.exp (‖B‖ + 1) := by rw [mul_div_cancel₀ _ hk_pos.ne']
        _ ≤ (ε / ((‖B‖ + 1) * Real.exp (‖B‖ + 1) + 1)) * Real.exp (‖B‖ + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
        _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg B, Real.exp_pos (‖B‖ + 1), mul_nonneg hε.le (norm_nonneg B)]
    simpa using hdiff_zero.add (tendsto_one_add_inv_smul_pow_exp B)
  have htr_cont : Continuous (fun M : CMat d ↦ M.trace.re) :=
    Complex.continuous_re.comp (continuous_finset_sum Finset.univ (fun i (M : CMat d) ↦ M i i)
      fun i _ ↦ (continuous_apply i).comp (continuous_apply i))
  exact (htr_cont.tendsto _).comp hmat_tendsto

/-- Pointwise convergence of `k * P₁(1 / k, y)` to `π / (4 * cosh(π y / 2)^2)`. -/
private lemma tendsto_mul_stripPoissonKernel₁_inv_nat (y : ℝ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * stripPoissonKernel₁ (1 / (k : ℝ)) y)
      atTop (𝓝 (Real.pi / (4 * Real.cosh (Real.pi * y / 2) ^ 2))) := by
  have hpi_k : Tendsto (fun k : ℕ ↦ Real.pi / (k : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_atTop_nhds_zero_nat.const_mul Real.pi
  have hnum : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.sin (Real.pi / (k : ℝ))) atTop (𝓝 Real.pi) := by
    have hsin_div := Real.tendsto_sin_div_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hpi_k, (eventually_ge_atTop 1).mono fun k hk ↦
        div_ne_zero Real.pi_ne_zero (by positivity : (0 : ℝ) < (k : ℝ)).ne'⟩)
    simpa only [mul_one, Function.comp_def] using (hsin_div.const_mul Real.pi).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have := Real.pi_ne_zero; have := hk_pos.ne'
        dsimp only [Function.comp_def]; field_simp)
  have hden : Tendsto (fun k : ℕ ↦
      2 * (Real.cosh (Real.pi * y) + Real.cos (Real.pi / (k : ℝ))))
      atTop (𝓝 (4 * Real.cosh (Real.pi * y / 2) ^ 2)) := by
    set u : ℝ := Real.pi * y / 2
    have hval : 2 * (Real.cosh (Real.pi * y) + Real.cos 0) = 4 * Real.cosh u ^ 2 := by
      rw [Real.cos_zero, show Real.pi * y = 2 * u by dsimp [u]; ring, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq u]
    simpa [Function.comp_def, ← hval] using
      (((Real.continuous_cos.tendsto 0).comp hpi_k).const_add (Real.cosh (Real.pi * y))).const_mul 2
  refine (hnum.div hden (by have := Real.cosh_pos (Real.pi * y / 2); positivity)).congr'
    ((eventually_ge_atTop 1).mono fun k _ ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [stripPoissonKernel₁_def, show Real.pi * (1 / (k : ℝ)) = Real.pi / (k : ℝ) by ring,
    mul_div_assoc]

private lemma integrable_exp_neg_pi_abs : Integrable (fun y : ℝ ↦ Real.exp (-(Real.pi * |y|))) := by
  rw [← integrableOn_univ, ← Iic_union_Ici]
  refine ((integrableOn_exp_mul_Iic Real.pi_pos 0).congr_fun
    (fun y hy ↦ by rw [abs_of_nonpos hy, mul_neg, neg_neg]) measurableSet_Iic).union ?_
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos Real.pi_pos) 0).congr_fun
    (fun y hy ↦ by rw [abs_of_pos hy, ← neg_mul]) measurableSet_Ioi

private lemma mul_stripPoissonKernel₁_inv_nat_le {k : ℕ} (hk : 2 ≤ k) (y : ℝ) :
    0 ≤ (k : ℝ) * stripPoissonKernel₁ (1 / (k : ℝ)) y ∧
      (k : ℝ) * stripPoissonKernel₁ (1 / (k : ℝ)) y ≤ Real.pi * Real.exp (-(Real.pi * |y|)) := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hθ : (1 / (k : ℝ)) ∈ Ioo 0 1 := ⟨div_pos one_pos hk_pos, (div_lt_one hk_pos).2 (by linarith)⟩
  refine ⟨mul_nonneg hk_pos.le (stripPoissonKernel₁_pos hθ y).le, ?_⟩
  rw [stripPoissonKernel₁_def, ← mul_div_assoc]
  have hcos : 0 ≤ Real.cos (Real.pi * (1 / (k : ℝ))) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg Real.pi_pos.le (one_div_nonneg.2 hk_pos.le),
        Real.pi_pos], by
      rw [mul_one_div, div_le_div_iff₀ hk_pos two_pos]; nlinarith [Real.pi_pos]⟩
  have hnum : (k : ℝ) * Real.sin (Real.pi * (1 / (k : ℝ))) ≤ Real.pi :=
    (mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) hk_pos.le).trans_eq (by field_simp)
  have hden : Real.exp (Real.pi * |y|) ≤
      2 * (Real.cosh (Real.pi * y) + Real.cos (Real.pi * (1 / (k : ℝ)))) := by
    have hcosh : 2 * Real.cosh (Real.pi * y) =
        Real.exp (Real.pi * |y|) + Real.exp (-(Real.pi * |y|)) := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy, Real.cosh_eq]; ring
      · rw [abs_of_nonpos hy, mul_neg, neg_neg, Real.cosh_eq]; ring
    linarith [Real.exp_pos (-(Real.pi * |y|))]
  exact (div_le_div₀ Real.pi_pos.le hnum (Real.exp_pos _) hden).trans_eq
    (by rw [Real.exp_neg, div_eq_mul_inv])

/-- Right-hand-side limit and change of variables `φ = gtAngle y` to `gtPhaseMeasure`. -/
private lemma tendsto_rhs_stripMatrixProd {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {n : ℕ} (H : Fin n → CMat d) :
    Tendsto (fun k : ℕ ↦
        ∫ y : ℝ, frobeniusNormSq (stripMatrixProd H (1 + (y : ℂ) * I)) *
          ((k : ℝ) * stripPoissonKernel₁ (1 / (k : ℝ)) y)) atTop
      (𝓝 (∫ φ : ℝ, frobeniusNormSq ((List.ofFn fun t : Fin n ↦
        NormedSpace.exp (Complex.exp ((φ : ℂ) * I) • H t)).prod)
        ∂gtPhaseMeasure)) := by
  let f₁ : ℝ → ℝ := fun y ↦ frobeniusNormSq (stripMatrixProd H (1 + (y : ℂ) * I))
  let C₁ : ℝ := (Fintype.card d : ℝ) * (∏ t : Fin n, Real.exp (2 * ‖H t‖)) ^ 2
  have hf₁_cont : Continuous f₁ := continuous_frobNormSq_stripMatrixProd_right H
  have hf₁_bd (y : ℝ) : 0 ≤ f₁ y ∧ f₁ y ≤ C₁ :=
    ⟨frobeniusNormSq_nonneg _, (frobeniusNormSq_le_card_mul_sq_norm _).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_stripMatrixProd_le H ⟨by simp, by simp⟩) 2)
        (Nat.cast_nonneg _))⟩
  have hlim_y : Tendsto (fun k : ℕ ↦
      ∫ y : ℝ, f₁ y * ((k : ℝ) * stripPoissonKernel₁ (1 / (k : ℝ)) y))
      atTop (𝓝 (∫ y : ℝ, f₁ y * (Real.pi / (4 * Real.cosh (Real.pi * y / 2) ^ 2)))) := by
    refine (tendsto_add_atTop_iff_nat 2).1 (tendsto_integral_of_dominated_convergence
      (fun y ↦ C₁ * (Real.pi * Real.exp (-(Real.pi * |y|))))
      (fun k ↦ (hf₁_cont.mul (continuous_const.mul
        (continuous_stripPoissonKernel₁ ⟨by positivity, by
          have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
          rw [div_lt_one (by linarith)]; linarith⟩))).aestronglyMeasurable)
      ((integrable_exp_neg_pi_abs.const_mul Real.pi).const_mul C₁)
      (fun k ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ (tendsto_mul_stripPoissonKernel₁_inv_nat y).comp
        (tendsto_add_atTop_nat 2) |>.const_mul (f₁ y)))
    have hbd := mul_stripPoissonKernel₁_inv_nat_le (by omega : 2 ≤ k + 2) y
    rw [Real.norm_of_nonneg (mul_nonneg (hf₁_bd y).1 hbd.1)]
    exact mul_le_mul (hf₁_bd y).2 hbd.2 hbd.1 (by positivity)
  let Φ : ℝ → ℝ := fun φ ↦
    frobeniusNormSq ((List.ofFn fun t : Fin n ↦
      NormedSpace.exp (Complex.exp ((φ : ℂ) * I) • H t)).prod)
  have hcov : ∫ y : ℝ, f₁ y * (Real.pi / (4 * Real.cosh (Real.pi * y / 2) ^ 2)) =
      ∫ φ : ℝ, Φ φ ∂gtPhaseMeasure := by
    have hrew : (fun y : ℝ ↦ f₁ y * (Real.pi / (4 * Real.cosh (Real.pi * y / 2) ^ 2))) =
        fun y : ℝ ↦ |Real.pi / (2 * Real.cosh (Real.pi * y / 2))| •
          (((1 / 2) * Real.cos (gtAngle y)) * Φ (gtAngle y)) := by
      ext y; rw [smul_eq_mul, abs_of_pos (div_pos Real.pi_pos (mul_pos two_pos (Real.cosh_pos _))),
        show f₁ y = Φ (gtAngle y) by dsimp [f₁, Φ]; rw [stripMatrixProd_one_add_imag_eq],
        ← half_cos_gtAngle_mul_deriv y]; ring
    rw [hrew, ← setIntegral_univ,
      ← MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun y _ ↦ (hasDerivAt_gtAngle y).hasDerivWithinAt) strictMono_gtAngle.injective.injOn
        (fun φ : ℝ ↦ ((1 / 2) * Real.cos φ) * Φ φ),
      Set.image_univ, range_gtAngle, MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← integral_gtPhaseMeasure]
  rwa [hcov] at hlim_y

/-- **Bounded multi-matrix Golden–Thompson inequality** (Garg–Lee–Song–Srivastava 2018,
Theorem 3.4, at Schatten exponent `p = π / 4`): for any finite family of `d × d` complex
Hermitian matrices `H₀, …, H_{n-1}`,
`Re Tr exp((π / 2) ∑_t H_t) ≤ ∫ ‖∏_t exp(e^{i φ} H_t)‖_HS^2 dμ(φ)` where `μ` is `gtPhaseMeasure`. -/
theorem bounded_multi_matrix_golden_thompson {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {n : ℕ} (H : Fin n → Matrix d d ℂ) (hH : ∀ t, (H t).IsHermitian) :
    ((NormedSpace.exp ((Real.pi / 2 : ℂ) • ∑ t : Fin n, H t)).trace).re ≤
      ∫ φ : ℝ, frobeniusNormSq ((List.ofFn fun t : Fin n ↦
        NormedSpace.exp (Complex.exp ((φ : ℂ) * I) • H t)).prod)
        ∂gtPhaseMeasure :=
  le_of_tendsto_of_tendsto (tendsto_trace_pow_stripMatrixProd_inv_nat hH)
    (tendsto_rhs_stripMatrixProd H)
    ((eventually_ge_atTop 2).mono fun _ hk ↦ trace_pow_stripMatrixProd_inv_nat_le hH hk)

/-- Scaled `d ^ (1 - π / 4)` bounded multi-matrix Golden–Thompson inequality (`\label{eq:matrix-gt}`
in `arXiv:2609.23098v1`): for any `s : ℝ` and Hermitian matrices `F₀, …, F_{n-1}`,
`Re Tr exp((π s / 4) ∑_t F_t) ≤ d ^ (1 - π / 4) * ∫ ‖∏_t exp((s / 2) e^{i φ} F_t)‖_HS^2 dμ(φ)`. -/
theorem bounded_multi_matrix_golden_thompson_scaled {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {n : ℕ} (s : ℝ) (F : Fin n → Matrix d d ℂ)
    (hF : ∀ t, (F t).IsHermitian) :
    ((NormedSpace.exp (((Real.pi * s / 4 : ℝ) : ℂ) • ∑ t : Fin n, F t)).trace).re ≤
      (Fintype.card d : ℝ) ^ (1 - Real.pi / 4) *
        ∫ φ : ℝ, frobeniusNormSq ((List.ofFn fun t : Fin n ↦
          NormedSpace.exp (((s / 2 : ℝ) * Complex.exp ((φ : ℂ) * I)) • F t)).prod)
          ∂gtPhaseMeasure := by
  let H : Fin n → CMat d := fun t ↦ (s / 2 : ℝ) • F t
  have hH : ∀ t, (H t).IsHermitian := fun t ↦ by
    dsimp [H]; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hF t).eq,
      star_trivial]
  have harg_lhs : ((Real.pi * s / 4 : ℝ) : ℂ) • ∑ t : Fin n, F t =
      (Real.pi / 2 : ℂ) • ∑ t : Fin n, H t := by
    dsimp [H]; rw [← Finset.smul_sum, ← IsScalarTower.algebraMap_smul ℂ (s / 2), smul_smul]
    refine congrArg (fun c : ℂ ↦ c • ∑ t : Fin n, F t) ?_
    change ((Real.pi * s / 4 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * ((s / 2 : ℝ) : ℂ)
    push_cast; ring
  have harg_rhs : (fun φ : ℝ ↦ frobeniusNormSq ((List.ofFn fun t : Fin n ↦
      NormedSpace.exp (Complex.exp ((φ : ℂ) * I) • H t)).prod)) =
      fun φ : ℝ ↦ frobeniusNormSq ((List.ofFn fun t : Fin n ↦
        NormedSpace.exp (((s / 2 : ℝ) * Complex.exp ((φ : ℂ) * I)) • F t)).prod)
      := by
    ext φ; dsimp [H]; congr 3; ext t
    rw [← IsScalarTower.algebraMap_smul ℂ (s / 2), smul_smul, mul_comm]; rfl
  rw [harg_lhs, ← harg_rhs]
  exact (bounded_multi_matrix_golden_thompson H hH).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.one_le_rpow (by exact_mod_cast Fintype.card_pos) (by linarith [Real.pi_le_four]))
      (integral_nonneg fun _ ↦ frobeniusNormSq_nonneg _))

end

end Papers.arxiv_2609_23098
