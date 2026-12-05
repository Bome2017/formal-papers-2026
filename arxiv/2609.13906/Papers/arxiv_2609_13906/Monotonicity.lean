module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, "Failure of Rockafellar's
   Sum Conjecture via an Explicit Non-(FPV) Operator", arXiv:2609.13906,
   https://arxiv.org/abs/2609.13906v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13906.Coordinates

import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Monotonicity of the Explicit Operator on $c_0(\mathbb{N}_0 \times \mathbb{N})$

This module proves the quadratic tail-energy identity `\eqref{eq:energy}`, its $4^{-b}$-weighted
block sum `\eqref{eq:weightedenergy}`, the pairwise duality pairing identity `\eqref{eq:monopair}`,
the geometric-series Lipschitz bound `\eqref{eq:lipschitz}` with constant $20/27$, and the
monotonicity of `botOperator`.

## Main declarations

- `Papers.arxiv_2609_13906.energy_identity`,
  `Papers.arxiv_2609_13906.weighted_energy_identity`: quadratic tail-energy identities
  `\eqref{eq:energy}` and `\eqref{eq:weightedenergy}`.
- `Papers.arxiv_2609_13906.pairing_botFunctional_sub`: exact pairwise pairing decomposition
  `\eqref{eq:monopair}` on $D$.
- `Papers.arxiv_2609_13906.tsum_sq_mul_inv_four_pow`,
  `Papers.arxiv_2609_13906.series_inv_pow_diff_sq_le`: series identity
  $\sum_{b \ge 1} b^2 4^{-b} = 20/27$ and bound `\eqref{eq:lipschitz}`.
- `Papers.arxiv_2609_13906.botOperator_isDualMonotone`: monotonicity of `botOperator`.

## Source correspondence

- `path_fpv_note20260912.tex` (`arXiv:2609.13906`):
  - Section 4, `\eqref{eq:energy}`–`\eqref{eq:weightedenergy}`: `energy_identity`,
    `weighted_energy_identity`.
  - Section 4, `\eqref{eq:monopair}`–`\eqref{eq:lipschitz}`: `pairing_botFunctional_sub`,
    `tsum_sq_mul_inv_four_pow`, `series_inv_pow_diff_sq_le`,
    `pairing_botFunctional_sub_same_sign`, `pairing_botFunctional_sub_opp_sign`,
    `botOperator_isDualMonotone`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2609_13906

/-! ### Quadratic Tail-Energy Identities (`\eqref{eq:energy}`–`\eqref{eq:weightedenergy}`) -/

private lemma finset_energy_identity (q : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N,
        (q j + 2 * ∑ m ∈ Finset.range (N - (j + 1)), q (j + 1 + m)) * q j =
      (∑ j ∈ Finset.range N, q j) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit :
        ∑ j ∈ Finset.range N,
          (q j + 2 * ∑ m ∈ Finset.range (N + 1 - (j + 1)), q (j + 1 + m)) * q j =
        (∑ j ∈ Finset.range N,
          (q j + 2 * ∑ m ∈ Finset.range (N - (j + 1)), q (j + 1 + m)) * q j) +
        2 * q N * ∑ j ∈ Finset.range N, q j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j < N := Finset.mem_range.1 hj
      have hsub : N + 1 - (j + 1) = (N - (j + 1)) + 1 := by omega
      rw [hsub, Finset.sum_range_succ]
      have hidx : j + 1 + (N - (j + 1)) = N := by omega
      rw [hidx]
      ring
    have hdiag : N + 1 - (N + 1) = 0 := Nat.sub_self _
    rw [hsplit, hdiag, ih]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    ring

private lemma summable_tail_weighted {q : ℕ → ℝ} (hq : Summable fun j ↦ |q j|) :
    Summable (fun j : ℕ ↦ (q j + 2 * ∑' m : ℕ, q (j + 1 + m)) * q j) := by
  have hq_sum : Summable q := summable_abs_iff.1 hq
  set C : ℝ := 3 * ∑' k : ℕ, |q k|
  refine (hq.mul_left C).of_norm_bounded fun j ↦ ?_
  have hshift_norm : Summable (fun m : ℕ ↦ |q (j + 1 + m)|) := by
    have h := (summable_nat_add_iff (j + 1)).2 hq
    simpa only [Nat.add_comm _ (j + 1)] using h
  have htail_abs : |∑' m : ℕ, q (j + 1 + m)| ≤ ∑' m : ℕ, |q (j + 1 + m)| := by
    have h1 : ‖∑' m : ℕ, q (j + 1 + m)‖ ≤ ∑' m : ℕ, ‖q (j + 1 + m)‖ :=
      norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hshift_norm)
    simp only [Real.norm_eq_abs] at h1
    exact h1
  have htail_le : ∑' m : ℕ, |q (j + 1 + m)| ≤ ∑' k : ℕ, |q k| := by
    have hsplit := hq.sum_add_tsum_nat_add (j + 1)
    have hshift_eq : (∑' m : ℕ, |q (j + 1 + m)|) = ∑' m : ℕ, |q (m + (j + 1))| :=
      tsum_congr fun m ↦ congrArg (fun n ↦ |q n|) (by omega)
    have hfin_nonneg : 0 ≤ ∑ k ∈ Finset.range (j + 1), |q k| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hfac : |q j + 2 * ∑' m : ℕ, q (j + 1 + m)| ≤ C := by
    have habs_qj : |q j| ≤ ∑' k : ℕ, |q k| := by
      have hsplit := hq.sum_add_tsum_nat_add (j + 1)
      have hle : |q j| ≤ ∑ k ∈ Finset.range (j + 1), |q k| :=
        Finset.single_le_sum (f := fun k ↦ |q k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_self j))
      have htail_nonneg : 0 ≤ ∑' m : ℕ, |q (m + (j + 1))| :=
        tsum_nonneg fun _ ↦ abs_nonneg _
      linarith
    set S : ℝ := ∑' k : ℕ, |q k|
    have hC : C = 3 * S := rfl
    calc
      |q j + 2 * ∑' m : ℕ, q (j + 1 + m)| ≤
          |q j| + |2 * ∑' m : ℕ, q (j + 1 + m)| := abs_add_le _ _
      _ = |q j| + 2 * |∑' m : ℕ, q (j + 1 + m)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |q j| + 2 * ∑' m : ℕ, |q (j + 1 + m)| := by linarith
      _ ≤ S + 2 * S := by linarith
      _ = C := by rw [hC]; ring
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hfac (abs_nonneg (q j))

/-- Quadratic tail-energy identity `\eqref{eq:energy}`: for every absolutely summable sequence
$(q_j)_{j \ge 0}$,
$\sum_{j \ge 0} \bigl(q_j + 2 \sum_{k > j} q_k\bigr) q_j = \bigl(\sum_{j \ge 0} q_j\bigr)^2$. -/
theorem energy_identity {q : ℕ → ℝ} (hq : Summable fun j ↦ |q j|) :
    ∑' j : ℕ, (q j + 2 * ∑' m : ℕ, q (j + 1 + m)) * q j =
      (∑' j : ℕ, q j) ^ 2 := by
  have hq_sum : Summable q := summable_abs_iff.1 hq
  have hlhs_sum : Summable (fun j : ℕ ↦ (q j + 2 * ∑' m : ℕ, q (j + 1 + m)) * q j) :=
    summable_tail_weighted hq
  have hpart_eq (N : ℕ) :
      ∑ j ∈ Finset.range N, (q j + 2 * ∑' m : ℕ, q (j + 1 + m)) * q j =
        (∑ j ∈ Finset.range N, q j) ^ 2 +
          2 * (∑ j ∈ Finset.range N, q j) * (∑' m : ℕ, q (m + N)) := by
    have htail_split :
        ∑ j ∈ Finset.range N, (q j + 2 * ∑' m : ℕ, q (j + 1 + m)) * q j =
        (∑ j ∈ Finset.range N,
          (q j + 2 * ∑ m ∈ Finset.range (N - (j + 1)), q (j + 1 + m)) * q j) +
        2 * (∑ j ∈ Finset.range N, q j) * (∑' m : ℕ, q (m + N)) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j < N := Finset.mem_range.1 hj
      have hshift : Summable (fun m : ℕ ↦ q (j + 1 + m)) := by
        have h := (summable_nat_add_iff (j + 1)).2 hq_sum
        simpa only [Nat.add_comm _ (j + 1)] using h
      have hs := hshift.sum_add_tsum_nat_add (N - (j + 1))
      have htail_eq : (∑' m : ℕ, q (j + 1 + (m + (N - (j + 1))))) =
          ∑' m : ℕ, q (m + N) :=
        tsum_congr fun m ↦ congrArg q (by omega)
      rw [← hs, htail_eq]
      ring
    rw [htail_split, finset_energy_identity q N]
  have htail_zero : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, q (m + N)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ ∑' k : ℕ, q k) atTop (𝓝 (∑' k : ℕ, q k)) :=
      tendsto_const_nhds
    have heq : (fun N : ℕ ↦ ∑' m : ℕ, q (m + N)) =
        (fun N : ℕ ↦ (∑' k : ℕ, q k) - ∑ k ∈ Finset.range N, q k) := by
      funext N
      linarith [hq_sum.sum_add_tsum_nat_add N]
    rw [heq]
    simpa only [sub_self] using hconst.sub hq_sum.hasSum.tendsto_sum_nat
  have hrhs_tendsto : Tendsto
      (fun N : ℕ ↦ (∑ j ∈ Finset.range N, q j) ^ 2 +
        2 * (∑ j ∈ Finset.range N, q j) * (∑' m : ℕ, q (m + N)))
      atTop (𝓝 ((∑' j : ℕ, q j) ^ 2 + 2 * (∑' j : ℕ, q j) * 0)) :=
    (hq_sum.hasSum.tendsto_sum_nat.pow 2).add
      ((tendsto_const_nhds.mul hq_sum.hasSum.tendsto_sum_nat).mul htail_zero)
  rw [← funext hpart_eq] at hrhs_tendsto
  have hlim := tendsto_nhds_unique hlhs_sum.hasSum.tendsto_sum_nat hrhs_tendsto
  simpa only [mul_zero, add_zero] using hlim

/-- Weighted block tail-energy identity `\eqref{eq:weightedenergy}`: for every absolutely summable
array $(q_{b,j})_{b, j \ge 0}$,
$\sum_{b \ge 1} 4^{-b} \sum_{j \ge 0} \bigl(q_{b,j} + 2 \sum_{k > j} q_{b,k}\bigr) q_{b,j} =
\sum_{b \ge 1} 4^{-b} \bigl(\sum_{j \ge 0} q_{b,j}\bigr)^2$. -/
theorem weighted_energy_identity {q : Index → ℝ} (hq : Summable fun i : Index ↦ |q i|) :
    ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) *
        ∑' j : ℕ, (q (b + 1, j) + 2 * ∑' m : ℕ, q (b + 1, j + 1 + m)) * q (b + 1, j) =
      ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) * (∑' j : ℕ, q (b + 1, j)) ^ 2 := by
  refine tsum_congr fun b ↦ ?_
  congr 1
  have hinj : Function.Injective (fun j : ℕ ↦ (b + 1, j)) := fun j₁ j₂ h ↦ (Prod.mk.inj h).2
  exact energy_identity (hq.comp_injective hinj)

/-! ### Pairwise Duality Pairing Identity (`\eqref{eq:monopair}`) -/

/-- Pairwise duality pairing identity `\eqref{eq:monopair}`: for $x, y \in D$,
$\langle x - y, Ax - Ay \rangle = (x_{0,0} - y_{0,0})^2 -
(x_{0,0} - y_{0,0})(\mathrm{sgn}(x_{0,0}) - \mathrm{sgn}(y_{0,0})) -
\sum_{b \ge 1} 4^{-b} \bigl(|x_{0,0}|^{-b} - |y_{0,0}|^{-b}\bigr)^2$. -/
theorem pairing_botFunctional_sub {x y : SpaceX} (hx : x ∈ botDomain) (hy : y ∈ botDomain) :
    (botFunctional x hx - botFunctional y hy) (x - y) =
      (x (0, 0) - y (0, 0)) ^ 2 -
        (x (0, 0) - y (0, 0)) *
          ((SignType.sign (x (0, 0)) : ℝ) - (SignType.sign (y (0, 0)) : ℝ)) -
        ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) *
          (1 / |x (0, 0)| ^ (b + 1) - 1 / |y (0, 0)| ^ (b + 1)) ^ 2 := by
  rw [strongDual_sub_apply_eq_tsum]
  have hrep : (fun i : Index ↦
      ((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm (botFunctional x hx) i -
        (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm (botFunctional y hy) i) *
        (x - y) i) =
      (fun i : Index ↦ (botCoord x i - botCoord y i) * (x i - y i)) := by
    funext i
    rw [dualEquiv_symm_botFunctional, dualEquiv_symm_botFunctional, botL1_apply, botL1_apply]
    rfl
  rw [hrep]
  let q : Index → ℝ := fun i ↦ botCoord x i - botCoord y i
  have hq_abs : Summable (fun i : Index ↦ |q i|) := by
    refine ((mem_botDomain_iff_abs.1 hx).2.add (mem_botDomain_iff_abs.1 hy).2).of_norm_bounded
      fun i ↦ ?_
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_sub (botCoord x i) (botCoord y i)
  have hterm_sum : Summable (fun i : Index ↦ q i * (x i - y i)) := by
    have hbdd : BddAbove (Set.range fun i : Index ↦ ‖x i - y i‖) := by
      refine ⟨‖x - y‖, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm (x - y) i
    obtain ⟨M, hM⟩ := hbdd
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM ⟨(0, 0), rfl⟩)
    refine (hq_abs.mul_right M).of_norm_bounded fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hi : |x i - y i| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM ⟨i, rfl⟩
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have hprod_cond := (summable_prod_of_nonneg (f := fun i : Index ↦ |q i * (x i - y i)|)
    (fun _ ↦ abs_nonneg _)).1 (summable_abs_iff.2 hterm_sum)
  have houter : Summable (fun b : ℕ ↦ ∑' j : ℕ, q (b, j) * (x (b, j) - y (b, j))) := by
    refine hprod_cond.2.of_norm_bounded fun b ↦ ?_
    calc
      ‖∑' j : ℕ, q (b, j) * (x (b, j) - y (b, j))‖ ≤
          ∑' j : ℕ, ‖q (b, j) * (x (b, j) - y (b, j))‖ :=
        norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hprod_cond.1 b)
      _ = ∑' j : ℕ, |q (b, j) * (x (b, j) - y (b, j))| := by
        simp only [Real.norm_eq_abs]
  have hiter : ∑' i : Index, (botCoord x i - botCoord y i) * (x i - y i) =
      ∑' b : ℕ, ∑' j : ℕ, q (b, j) * (x (b, j) - y (b, j)) :=
    hterm_sum.tsum_prod
  have hb0 : ∑' j : ℕ, q (0, j) * (x (0, j) - y (0, j)) =
      (x (0, 0) - y (0, 0)) ^ 2 -
        (x (0, 0) - y (0, 0)) *
          ((SignType.sign (x (0, 0)) : ℝ) - (SignType.sign (y (0, 0)) : ℝ)) := by
    have hrow0 : Summable (fun j : ℕ ↦ q (0, j) * (x (0, j) - y (0, j))) :=
      summable_abs_iff.1 (hprod_cond.1 0)
    rw [hrow0.tsum_eq_zero_add]
    have hrest : ∑' m : ℕ, q (0, m + 1) * (x (0, m + 1) - y (0, m + 1)) = 0 := by
      simp [q, botCoord_zero_of_ne_zero _ (Nat.succ_ne_zero _)]
    rw [hrest, add_zero]
    simp only [q, botCoord_zero_zero]
    ring
  have hb_succ (b : ℕ) :
      ∑' j : ℕ, q (b + 1, j) * (x (b + 1, j) - y (b + 1, j)) =
        -((4 : ℝ)⁻¹ ^ (b + 1) *
          ∑' j : ℕ, (q (b + 1, j) + 2 * ∑' m : ℕ, q (b + 1, j + 1 + m)) * q (b + 1, j)) := by
    have hrow : Summable (fun j : ℕ ↦ q (b + 1, j) * (x (b + 1, j) - y (b + 1, j))) :=
      summable_abs_iff.1 (hprod_cond.1 (b + 1))
    have hterm_eq :
        (fun j : ℕ ↦ q (b + 1, j) * (x (b + 1, j) - y (b + 1, j))) =
        (fun j : ℕ ↦ -((4 : ℝ)⁻¹ ^ (b + 1)) *
          ((q (b + 1, j) + 2 * ∑' m : ℕ, q (b + 1, j + 1 + m)) * q (b + 1, j))) := by
      funext j
      rw [x_eq_tail_botCoord hx (Nat.succ_ne_zero b) j,
        x_eq_tail_botCoord hy (Nat.succ_ne_zero b) j]
      have hx_s : Summable (fun m : ℕ ↦ botCoord x (b + 1, j + 1 + m)) := by
        have h := (summable_nat_add_iff (j + 1)).2 (summable_botCoord_block hx (b + 1))
        simpa only [Nat.add_comm _ (j + 1)] using h
      have hy_s : Summable (fun m : ℕ ↦ botCoord y (b + 1, j + 1 + m)) := by
        have h := (summable_nat_add_iff (j + 1)).2 (summable_botCoord_block hy (b + 1))
        simpa only [Nat.add_comm _ (j + 1)] using h
      have hq_tsum : (∑' m : ℕ, q (b + 1, j + 1 + m)) =
          (∑' m : ℕ, botCoord x (b + 1, j + 1 + m)) -
            ∑' m : ℕ, botCoord y (b + 1, j + 1 + m) :=
        hx_s.tsum_sub hy_s
      dsimp only [q] at hq_tsum ⊢
      rw [hq_tsum]
      simp only [Nat.succ_eq_add_one]
      ring
    rw [hterm_eq, tsum_mul_left, neg_mul]
  have hblock_sq (b : ℕ) :
      (∑' j : ℕ, q (b + 1, j)) ^ 2 =
        (1 / |x (0, 0)| ^ (b + 1) - 1 / |y (0, 0)| ^ (b + 1)) ^ 2 := by
    have hq_tsum : (∑' j : ℕ, q (b + 1, j)) =
        (∑' j : ℕ, botCoord x (b + 1, j)) - ∑' j : ℕ, botCoord y (b + 1, j) :=
      (summable_botCoord_block hx (b + 1)).tsum_sub (summable_botCoord_block hy (b + 1))
    rw [hq_tsum, tsum_botCoord_block hx (Nat.succ_ne_zero b),
      tsum_botCoord_block hy (Nat.succ_ne_zero b)]
  rw [hiter, houter.tsum_eq_zero_add, hb0]
  simp_rw [hb_succ, tsum_neg]
  rw [weighted_energy_identity hq_abs]
  simp_rw [hblock_sq]
  ring

/-! ### Series Bound (`\eqref{eq:lipschitz}`) and Monotonicity -/

private lemma nat_sq_le_two_mul_three_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ 2 * (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h3n : (3 : ℝ) ≤ (3 : ℝ) ^ n := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn
        simpa only [pow_one] using h
      push_cast
      rw [pow_succ (3 : ℝ) n]
      simp only [pow_two] at ih ⊢
      nlinarith

private lemma partial_sum_sq_mul_inv_four (N : ℕ) :
    ∑ b ∈ Finset.range N, ((b + 1 : ℝ) ^ 2) * (4 : ℝ)⁻¹ ^ (b + 1) =
      20 / 27 - (4 : ℝ)⁻¹ ^ N * (9 * (N : ℝ) ^ 2 + 24 * (N : ℝ) + 20) / 27 := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.cast_zero]
    norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ (4 : ℝ)⁻¹ N]
    ring

/-- Exact series value $\sum_{b \ge 1} b^2 4^{-b} = 20 / 27$ (`Section 4`). -/
theorem tsum_sq_mul_inv_four_pow :
    ∑' b : ℕ, ((b + 1 : ℝ) ^ 2) * (4 : ℝ)⁻¹ ^ (b + 1) = 20 / 27 := by
  have hrem_tendsto : Tendsto
      (fun N : ℕ ↦ (4 : ℝ)⁻¹ ^ N * (9 * (N : ℝ) ^ 2 + 24 * (N : ℝ) + 20) / 27)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero (g := fun N : ℕ ↦ (110 / 27 : ℝ) * (3 / 4 : ℝ) ^ N)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · have hnonneg : 0 ≤ (4 : ℝ)⁻¹ ^ N * (9 * (N : ℝ) ^ 2 + 24 * (N : ℝ) + 20) / 27 := by
        positivity
      rw [Real.norm_of_nonneg hnonneg]
      have hsq := nat_sq_le_two_mul_three_pow N
      set Q : ℝ := (N : ℝ) ^ 2
      set P : ℝ := (3 : ℝ) ^ N
      have hN_le : (N : ℝ) ≤ Q + 1 := by
        have hsq1 : 0 ≤ ((N : ℝ) - 1) ^ 2 := sq_nonneg _
        dsimp only [Q]
        linarith
      have h3pos : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
      have hpoly : 9 * Q + 24 * (N : ℝ) + 20 ≤ 110 * P := by linarith
      have hpow_eq : (4 : ℝ)⁻¹ ^ N * P = (3 / 4 : ℝ) ^ N := by
        dsimp only [P]
        rw [← mul_pow]
        norm_num
      calc
        (4 : ℝ)⁻¹ ^ N * (9 * Q + 24 * (N : ℝ) + 20) / 27
        _ ≤ (4 : ℝ)⁻¹ ^ N * (110 * P) / 27 := by gcongr
        _ = (110 / 27 : ℝ) * ((4 : ℝ)⁻¹ ^ N * P) := by ring
        _ = (110 / 27 : ℝ) * (3 / 4 : ℝ) ^ N := by rw [hpow_eq]
    · simpa only [mul_zero] using
        tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1))
  have hpart_tendsto : Tendsto
      (fun N : ℕ ↦ ∑ b ∈ Finset.range N, ((b + 1 : ℝ) ^ 2) * (4 : ℝ)⁻¹ ^ (b + 1))
      atTop (𝓝 (20 / 27 - 0)) := by
    rw [funext partial_sum_sq_mul_inv_four]
    exact tendsto_const_nhds.sub hrem_tendsto
  have hsum : Summable (fun b : ℕ ↦ ((b + 1 : ℝ) ^ 2) * (4 : ℝ)⁻¹ ^ (b + 1)) := by
    refine summable_of_sum_range_le (c := 20 / 27) (fun _ ↦ by positivity) fun N ↦ ?_
    rw [partial_sum_sq_mul_inv_four]
    have hrem_nonneg : 0 ≤ (4 : ℝ)⁻¹ ^ N * (9 * (N : ℝ) ^ 2 + 24 * (N : ℝ) + 20) / 27 := by
      positivity
    linarith
  have hlim := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hpart_tendsto
  simpa only [sub_zero] using hlim

/-- Elementary mean-value bound: for $u, v > 1$ and $b \ge 1$,
$|u^{-b} - v^{-b}| \le b |u - v|$. -/
theorem inv_pow_sub_inv_pow_le {u v : ℝ} (hu : 1 < u) (hv : 1 < v) (b : ℕ) :
    |1 / u ^ b - 1 / v ^ b| ≤ (b : ℝ) * |u - v| := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hub : 0 < u ^ b := pow_pos hu0 b
  have hvb : 0 < v ^ b := pow_pos hv0 b
  have hgeom : v ^ b - u ^ b =
      (∑ k ∈ Finset.range b, v ^ k * u ^ (b - 1 - k)) * (v - u) :=
    (geom_sum₂_mul v u b).symm
  have hid : 1 / u ^ b - 1 / v ^ b =
      (v - u) * (∑ k ∈ Finset.range b, v ^ k * u ^ (b - 1 - k)) / (u ^ b * v ^ b) := by
    calc
      1 / u ^ b - 1 / v ^ b = (v ^ b - u ^ b) / (u ^ b * v ^ b) := by
        field_simp [hub.ne', hvb.ne']
      _ = (v - u) * (∑ k ∈ Finset.range b, v ^ k * u ^ (b - 1 - k)) / (u ^ b * v ^ b) := by
        rw [hgeom, mul_comm]
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range b, v ^ k * u ^ (b - 1 - k) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_le : ∑ k ∈ Finset.range b, v ^ k * u ^ (b - 1 - k) ≤ (b : ℝ) * (u ^ b * v ^ b) := by
    have hterm : ∀ k ∈ Finset.range b, v ^ k * u ^ (b - 1 - k) ≤ u ^ b * v ^ b := by
      intro k hk
      have hkb : k < b := Finset.mem_range.1 hk
      have hv_le : v ^ k ≤ v ^ b :=
        pow_le_pow_right₀ hv.le (by omega)
      have hu_le : u ^ (b - 1 - k) ≤ u ^ b :=
        pow_le_pow_right₀ hu.le (by omega)
      calc
        v ^ k * u ^ (b - 1 - k) ≤ v ^ b * u ^ b :=
          mul_le_mul hv_le hu_le (pow_nonneg hu0.le _) (pow_nonneg hv0.le b)
        _ = u ^ b * v ^ b := mul_comm _ _
    calc
      ∑ k ∈ Finset.range b, v ^ k * u ^ (b - 1 - k) ≤
          ∑ _ ∈ Finset.range b, (u ^ b * v ^ b) := Finset.sum_le_sum hterm
      _ = (b : ℝ) * (u ^ b * v ^ b) := by simp
  rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hub hvb), abs_of_nonneg hsum_nonneg,
    abs_sub_comm]
  rw [div_le_iff₀ (mul_pos hub hvb)]
  calc
    |u - v| * (∑ k ∈ Finset.range b, v ^ k * u ^ (b - 1 - k)) ≤
        |u - v| * ((b : ℝ) * (u ^ b * v ^ b)) :=
      mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = (b : ℝ) * |u - v| * (u ^ b * v ^ b) := by ring

/-- Series Lipschitz bound `\eqref{eq:lipschitz}`: for $x, y \in D$,
$\sum_{b \ge 1} 4^{-b} \bigl(|x_{0,0}|^{-b} - |y_{0,0}|^{-b}\bigr)^2 \le
\frac{20}{27} (|x_{0,0}| - |y_{0,0}|)^2$. -/
theorem series_inv_pow_diff_sq_le {x y : SpaceX} (hx : x ∈ botDomain) (hy : y ∈ botDomain) :
    ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) *
        (1 / |x (0, 0)| ^ (b + 1) - 1 / |y (0, 0)| ^ (b + 1)) ^ 2 ≤
      (20 / 27 : ℝ) * (|x (0, 0)| - |y (0, 0)|) ^ 2 := by
  have hx1 : 1 < |x (0, 0)| := (mem_botDomain_iff.1 hx).1
  have hy1 : 1 < |y (0, 0)| := (mem_botDomain_iff.1 hy).1
  have hsum20 : Summable (fun b : ℕ ↦ ((b + 1 : ℝ) ^ 2) * (4 : ℝ)⁻¹ ^ (b + 1)) := by
    refine summable_of_sum_range_le (c := 20 / 27) (fun _ ↦ by positivity) fun N ↦ ?_
    rw [partial_sum_sq_mul_inv_four]
    have hrem : 0 ≤ (4 : ℝ)⁻¹ ^ N * (9 * (N : ℝ) ^ 2 + 24 * (N : ℝ) + 20) / 27 := by
      positivity
    linarith
  have hdom : Summable (fun b : ℕ ↦
      ((b + 1 : ℝ) ^ 2) * (4 : ℝ)⁻¹ ^ (b + 1) * (|x (0, 0)| - |y (0, 0)|) ^ 2) :=
    hsum20.mul_right _
  have hpt (b : ℕ) :
      (4 : ℝ)⁻¹ ^ (b + 1) * (1 / |x (0, 0)| ^ (b + 1) - 1 / |y (0, 0)| ^ (b + 1)) ^ 2 ≤
        ((b + 1 : ℝ) ^ 2) * (4 : ℝ)⁻¹ ^ (b + 1) * (|x (0, 0)| - |y (0, 0)|) ^ 2 := by
    have hmv := inv_pow_sub_inv_pow_le hx1 hy1 (b + 1)
    push_cast at hmv
    have hdiff_nn : 0 ≤ |1 / |x (0, 0)| ^ (b + 1) - 1 / |y (0, 0)| ^ (b + 1)| := abs_nonneg _
    have hsq : |1 / |x (0, 0)| ^ (b + 1) - 1 / |y (0, 0)| ^ (b + 1)| ^ 2 ≤
        ((b + 1 : ℝ) * abs (|x (0, 0)| - |y (0, 0)|)) ^ 2 := by
      nlinarith
    rw [mul_pow, sq_abs, sq_abs] at hsq
    calc
      (4 : ℝ)⁻¹ ^ (b + 1) * (1 / |x (0, 0)| ^ (b + 1) - 1 / |y (0, 0)| ^ (b + 1)) ^ 2 ≤
          (4 : ℝ)⁻¹ ^ (b + 1) * ((b + 1 : ℝ) ^ 2 * (|x (0, 0)| - |y (0, 0)|) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((b + 1 : ℝ) ^ 2) * (4 : ℝ)⁻¹ ^ (b + 1) * (|x (0, 0)| - |y (0, 0)|) ^ 2 := by ring
  have hsummable_lhs : Summable (fun b : ℕ ↦
      (4 : ℝ)⁻¹ ^ (b + 1) * (1 / |x (0, 0)| ^ (b + 1) - 1 / |y (0, 0)| ^ (b + 1)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hdom
  calc
    ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) *
        (1 / |x (0, 0)| ^ (b + 1) - 1 / |y (0, 0)| ^ (b + 1)) ^ 2 ≤
      ∑' b : ℕ, ((b + 1 : ℝ) ^ 2) * (4 : ℝ)⁻¹ ^ (b + 1) * (|x (0, 0)| - |y (0, 0)|) ^ 2 :=
      hsummable_lhs.tsum_le_tsum hpt hdom
    _ = (∑' b : ℕ, ((b + 1 : ℝ) ^ 2) * (4 : ℝ)⁻¹ ^ (b + 1)) * (|x (0, 0)| - |y (0, 0)|) ^ 2 :=
      tsum_mul_right
    _ = (20 / 27 : ℝ) * (|x (0, 0)| - |y (0, 0)|) ^ 2 := by rw [tsum_sq_mul_inv_four_pow]

/-- Same-sign monotonicity bound (`Section 4`): if $x, y \in D$ have first coordinates of the
same sign, then $\langle x - y, Ax - Ay \rangle \ge \frac{7}{27} (x_{0,0} - y_{0,0})^2 \ge 0$. -/
theorem pairing_botFunctional_sub_same_sign {x y : SpaceX} (hx : x ∈ botDomain)
    (hy : y ∈ botDomain) (hsign : SignType.sign (x (0, 0)) = SignType.sign (y (0, 0))) :
    (7 / 27 : ℝ) * (x (0, 0) - y (0, 0)) ^ 2 ≤
      (botFunctional x hx - botFunctional y hy) (x - y) := by
  have hx1 : 1 < |x (0, 0)| := (mem_botDomain_iff.1 hx).1
  have hy1 : 1 < |y (0, 0)| := (mem_botDomain_iff.1 hy).1
  have habs_sq : (|x (0, 0)| - |y (0, 0)|) ^ 2 = (x (0, 0) - y (0, 0)) ^ 2 := by
    rcases lt_trichotomy (x (0, 0)) 0 with hxneg | hx0 | hxpos
    · have hyneg : y (0, 0) < 0 := by
        have hsx : SignType.sign (x (0, 0)) = -1 := sign_neg hxneg
        rw [hsx] at hsign
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with hy0 | hypos
        · rw [← hy0, sign_zero] at hsign
          cases hsign
        · rw [sign_pos hypos] at hsign
          cases hsign
      rw [abs_of_neg hxneg, abs_of_neg hyneg]
      ring
    · rw [hx0, abs_zero] at hx1
      linarith
    · have hypos : 0 < y (0, 0) := by
        have hsx : SignType.sign (x (0, 0)) = 1 := sign_pos hxpos
        rw [hsx] at hsign
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hyneg | hy0
        · rw [sign_neg hyneg] at hsign
          cases hsign
        · rw [hy0, sign_zero] at hsign
          cases hsign
      rw [abs_of_pos hxpos, abs_of_pos hypos]
  rw [pairing_botFunctional_sub hx hy, hsign, sub_self, mul_zero, sub_zero]
  have hlip := series_inv_pow_diff_sq_le hx hy
  rw [habs_sq] at hlip
  linarith

/-- Opposite-sign strict monotonicity bound (`Section 4`): if $x, y \in D$ have first coordinates
of opposite signs, then $\langle x - y, Ax - Ay \rangle > 0$. -/
theorem pairing_botFunctional_sub_opp_sign {x y : SpaceX} (hx : x ∈ botDomain)
    (hy : y ∈ botDomain) (hsign : SignType.sign (x (0, 0)) ≠ SignType.sign (y (0, 0))) :
    0 < (botFunctional x hx - botFunctional y hy) (x - y) := by
  have hx1 : 1 < |x (0, 0)| := (mem_botDomain_iff.1 hx).1
  have hy1 : 1 < |y (0, 0)| := (mem_botDomain_iff.1 hy).1
  have hmain : ∀ u v : SpaceX, ∀ hu : u ∈ botDomain, ∀ hv : v ∈ botDomain,
      1 < u (0, 0) → v (0, 0) < -1 →
      0 < (botFunctional u hu - botFunctional v hv) (u - v) := by
    intro u v hu hv hu_gt hv_lt
    have hsu : (SignType.sign (u (0, 0)) : ℝ) = 1 := by
      rw [sign_pos (by linarith), SignType.coe_one]
    have hsv : (SignType.sign (v (0, 0)) : ℝ) = -1 := by
      rw [sign_neg (by linarith), SignType.coe_neg, SignType.coe_one]
    have habs_u : |u (0, 0)| = u (0, 0) := abs_of_pos (by linarith)
    have habs_v : |v (0, 0)| = -v (0, 0) := abs_of_neg (by linarith)
    have hlip_uv := series_inv_pow_diff_sq_le hu hv
    rw [habs_u, habs_v] at hlip_uv
    rw [pairing_botFunctional_sub hu hv, hsu, hsv, habs_u, habs_v]
    nlinarith [sq_nonneg (u (0, 0) + v (0, 0))]
  rcases lt_trichotomy (x (0, 0)) 0 with hxneg | hx0 | hxpos
  · rcases lt_trichotomy (y (0, 0)) 0 with hyneg | hy0 | hypos
    · exact absurd ((sign_neg hxneg).trans (sign_neg hyneg).symm) hsign
    · rw [hy0, abs_zero] at hy1
      linarith
    · rw [abs_of_neg hxneg] at hx1
      rw [abs_of_pos hypos] at hy1
      have hpos := hmain y x hy hx (by linarith) (by linarith)
      have hsym : (botFunctional x hx - botFunctional y hy) (x - y) =
          (botFunctional y hy - botFunctional x hx) (y - x) := by
        rw [sub_apply, sub_apply, map_sub, map_sub, map_sub, map_sub]
        ring
      rwa [hsym]
  · rw [hx0, abs_zero] at hx1
    linarith
  · rcases lt_trichotomy (y (0, 0)) 0 with hyneg | hy0 | hypos
    · rw [abs_of_pos hxpos] at hx1
      rw [abs_of_neg hyneg] at hy1
      exact hmain x y hx hy (by linarith) (by linarith)
    · rw [hy0, abs_zero] at hy1
      linarith
    · exact absurd ((sign_pos hxpos).trans (sign_pos hypos).symm) hsign

/-- The operator $A : c_0(I) \rightrightarrows \ell^1(I)$ is monotone (`Section 4`). -/
theorem botOperator_isDualMonotone :
    MonotoneOperator.IsDualMonotone botOperator := by
  intro x a ha y c hc
  rcases mem_botOperator_iff.1 ha with ⟨hx, rfl⟩
  rcases mem_botOperator_iff.1 hc with ⟨hy, rfl⟩
  by_cases hsign : SignType.sign (x (0, 0)) = SignType.sign (y (0, 0))
  · have h := pairing_botFunctional_sub_same_sign hx hy hsign
    exact le_trans (by positivity) h
  · exact (pairing_botFunctional_sub_opp_sign hx hy hsign).le

end Papers.arxiv_2609_13906
