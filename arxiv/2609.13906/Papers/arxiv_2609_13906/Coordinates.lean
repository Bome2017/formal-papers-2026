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

public import Papers.arxiv_2609_13906.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Coordinate Identities, Matrix Operators, and Domain Examples

This module establishes the block-wise coordinate identities for $x \in D$, the bounded
upper-Toeplitz operator $T : \ell^1(\mathbb{N}) \to c_0(\mathbb{N})$ of norm $2$ together with the
lower-triangular operator $H$, and the explicit family of domain points realizing every first
coordinate in $(-\infty, -1) \cup (1, +\infty)$.

## Main declarations

- `Papers.arxiv_2609_13906.botCoord_block_zero`,
  `Papers.arxiv_2609_13906.botCoord_add_succ`,
  `Papers.arxiv_2609_13906.x_eq_tail_botCoord`,
  `Papers.arxiv_2609_13906.tsum_botCoord_block`,
  `Papers.arxiv_2609_13906.norm_botFunctional_ge`: coordinate identities and norm lower bound
  for $x \in D$.
- `Papers.arxiv_2609_13906.upperToeplitzT`,
  `Papers.arxiv_2609_13906.norm_upperToeplitzT_eq_two`,
  `Papers.arxiv_2609_13906.lowerTriangularH`,
  `Papers.arxiv_2609_13906.block_eq_neg_pow_upperToeplitzT`: matrix relations on each block
  $b \ge 1$.
- `Papers.arxiv_2609_13906.botCoord_examplePoint`,
  `Papers.arxiv_2609_13906.examplePoint_mem_botDomain`,
  `Papers.arxiv_2609_13906.firstCoord_image_botDomain`: explicit domain witnesses and
  surjectivity of $x \mapsto x_{0,0}$ onto $(-\infty, -1) \cup (1, +\infty)$.

## Source correspondence

- `path_fpv_note20260912.tex` (`arXiv:2609.13906`):
  - Section 3, `\label{lem:coordinates}` (`\eqref{eq:start}`–`\eqref{eq:normbound}`):
    `botCoord_block_zero`, `botCoord_add_succ`, `x_eq_tail_botCoord`, `tsum_botCoord_block`,
    `norm_botFunctional_ge`.
  - Section 3, `\eqref{eq:matrixrelation}`–`\eqref{eq:matrix}` and forward matrix $H$:
    `upperToeplitzT`, `norm_upperToeplitzT_eq_two`, `lowerTriangularH`,
    `block_eq_neg_pow_upperToeplitzT`, `botCoord_block_eq_lowerTriangularH`.
  - Section 3, `\label{lem:examples}` (`\eqref{eq:examples}`–`\eqref{eq:examplevalues}`):
    `botCoord_examplePoint`, `examplePoint_mem_botDomain`, `firstCoord_image_botDomain`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2609_13906

/-! ### Coordinate Identities on $D$ -/

/-- Starting identity `\eqref{eq:start}`: for $b \ge 1$,
$(Ax)_{b,0} = 4^b x_{b,0} + 2/|x_{0,0}|^b$. -/
theorem botCoord_block_zero (x : SpaceX) {b : ℕ} (hb : b ≠ 0) :
    botCoord x (b, 0) = (4 : ℝ) ^ b * x (b, 0) + 2 / |x (0, 0)| ^ b := by
  rw [botCoord_of_ne_zero x hb 0]
  simp

/-- Adjacent-coordinate recurrence `\eqref{eq:recurrence}`: for $b \ge 1$ and $j \ge 0$,
$(Ax)_{b,j} + (Ax)_{b,j+1} = 4^b (x_{b,j+1} - x_{b,j})$. -/
theorem botCoord_add_succ (x : SpaceX) {b : ℕ} (hb : b ≠ 0) (j : ℕ) :
    botCoord x (b, j) + botCoord x (b, j + 1) =
      (4 : ℝ) ^ b * (x (b, j + 1) - x (b, j)) := by
  rw [botCoord_of_ne_zero x hb j, botCoord_of_ne_zero x hb (j + 1), Finset.sum_range_succ]
  have hcancel :
      (∑ k ∈ Finset.range j, (-1 : ℝ) ^ (j - k) * x (b, k)) +
        ∑ k ∈ Finset.range j, (-1 : ℝ) ^ (j + 1 - k) * x (b, k) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k < j := Finset.mem_range.1 hk
    have hpow : j + 1 - k = (j - k) + 1 := by omega
    rw [hpow, pow_succ]
    ring
  have hlast : (-1 : ℝ) ^ (j + 1 - j) = -1 := by
    have : j + 1 - j = 1 := by omega
    rw [this, pow_one]
  have hsign : 2 * (-1 : ℝ) ^ j / |x (0, 0)| ^ b +
      2 * (-1 : ℝ) ^ (j + 1) / |x (0, 0)| ^ b = 0 := by
    rw [pow_succ]
    ring
  calc
    (4 : ℝ) ^ b * (x (b, j) + 2 * ∑ k ∈ Finset.range j, (-1 : ℝ) ^ (j - k) * x (b, k)) +
        2 * (-1 : ℝ) ^ j / |x (0, 0)| ^ b +
      ((4 : ℝ) ^ b * (x (b, j + 1) +
        2 * (∑ k ∈ Finset.range j, (-1 : ℝ) ^ (j + 1 - k) * x (b, k) +
          (-1 : ℝ) ^ (j + 1 - j) * x (b, j))) +
        2 * (-1 : ℝ) ^ (j + 1) / |x (0, 0)| ^ b)
    _ = (4 : ℝ) ^ b * (x (b, j + 1) + x (b, j) + 2 * (-1 : ℝ) ^ (j + 1 - j) * x (b, j) +
          2 * ((∑ k ∈ Finset.range j, (-1 : ℝ) ^ (j - k) * x (b, k)) +
            ∑ k ∈ Finset.range j, (-1 : ℝ) ^ (j + 1 - k) * x (b, k))) +
        (2 * (-1 : ℝ) ^ j / |x (0, 0)| ^ b + 2 * (-1 : ℝ) ^ (j + 1) / |x (0, 0)| ^ b) := by
          ring
    _ = (4 : ℝ) ^ b * (x (b, j + 1) - x (b, j)) := by
          rw [hcancel, hlast, hsign]
          ring

/-- Telescoping partial sum of the adjacent recurrence from `j` to `j + n`. -/
theorem partial_sum_botCoord_recurrence (x : SpaceX) {b : ℕ} (hb : b ≠ 0) (j n : ℕ) :
    botCoord x (b, j) +
      2 * ∑ m ∈ Finset.range n, botCoord x (b, j + 1 + m) +
      botCoord x (b, j + 1 + n) =
      (4 : ℝ) ^ b * (x (b, j + 1 + n) - x (b, j)) := by
  induction n with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] using
      botCoord_add_succ x hb j
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep := botCoord_add_succ x hb (j + 1 + n)
    have hidx : j + 1 + n + 1 = j + 1 + (n + 1) := by omega
    rw [hidx] at hstep
    linarith

/-- For any `x : SpaceX` and block `b : ℕ`, the coordinate sequence `j ↦ x (b, j)` tends to `0`. -/
theorem tendsto_coord_atTop (x : SpaceX) (b : ℕ) :
    Tendsto (fun j : ℕ ↦ x (b, j)) atTop (𝓝 0) := by
  have hinj : Function.Injective (fun j : ℕ ↦ (b, j)) := fun j₁ j₂ h ↦ (Prod.mk.inj h).2
  exact x.tendsto_cofinite.comp (hinj.tendsto_cofinite.comp Nat.cofinite_eq_atTop.symm.le)

/-- For `x ∈ botDomain` and any `b : ℕ`, the block sequence `j ↦ botCoord x (b, j)` is
summable. -/
theorem summable_botCoord_block {x : SpaceX} (hx : x ∈ botDomain) (b : ℕ) :
    Summable (fun j : ℕ ↦ botCoord x (b, j)) := by
  have hinj : Function.Injective (fun j : ℕ ↦ (b, j)) := fun j₁ j₂ h ↦ (Prod.mk.inj h).2
  exact (mem_botDomain_iff.1 hx).2.comp_injective hinj

/-- For `x ∈ botDomain` and any `b : ℕ`, `j ↦ |botCoord x (b, j)|` is summable. -/
theorem summable_abs_botCoord_block {x : SpaceX} (hx : x ∈ botDomain) (b : ℕ) :
    Summable (fun j : ℕ ↦ |botCoord x (b, j)|) :=
  summable_abs_iff.2 (summable_botCoord_block hx b)

/-- Tail representation `\eqref{eq:tail}`: for $x \in D$, $b \ge 1$, and $j \ge 0$,
$x_{b,j} = -4^{-b} \bigl((Ax)_{b,j} + 2 \sum_{k > j} (Ax)_{b,k}\bigr)$. -/
theorem x_eq_tail_botCoord {x : SpaceX} (hx : x ∈ botDomain) {b : ℕ} (hb : b ≠ 0) (j : ℕ) :
    x (b, j) =
      -((4 : ℝ)⁻¹ ^ b) *
        (botCoord x (b, j) + 2 * ∑' m : ℕ, botCoord x (b, j + 1 + m)) := by
  have hsum_shift : Summable (fun m : ℕ ↦ botCoord x (b, j + 1 + m)) := by
    have h := (summable_nat_add_iff (j + 1)).2 (summable_botCoord_block hx b)
    simpa only [Nat.add_comm _ (j + 1)] using h
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ botCoord x (b, j) +
        2 * ∑ m ∈ Finset.range n, botCoord x (b, j + 1 + m) +
        botCoord x (b, j + 1 + n))
      atTop (𝓝 (botCoord x (b, j) + 2 * ∑' m : ℕ, botCoord x (b, j + 1 + m) + 0)) := by
    refine (tendsto_const_nhds.add
      (tendsto_const_nhds.mul hsum_shift.hasSum.tendsto_sum_nat)).add ?_
    exact hsum_shift.tendsto_atTop_zero
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ (4 : ℝ) ^ b * (x (b, j + 1 + n) - x (b, j)))
      atTop (𝓝 ((4 : ℝ) ^ b * (0 - x (b, j)))) := by
    have hx_shift : Tendsto (fun n : ℕ ↦ x (b, j + 1 + n)) atTop (𝓝 0) := by
      have h1 : (fun n : ℕ ↦ x (b, j + 1 + n)) =
          (fun m : ℕ ↦ x (b, m)) ∘ (fun n : ℕ ↦ n + (j + 1)) := by
        funext n
        simp only [Function.comp_apply]
        refine congrArg x (Prod.ext rfl (by omega))
      rw [h1]
      exact (tendsto_coord_atTop x b).comp (tendsto_add_atTop_nat (j + 1))
    exact tendsto_const_nhds.mul (hx_shift.sub tendsto_const_nhds)
  have heq_fn :
      (fun n : ℕ ↦ botCoord x (b, j) +
        2 * ∑ m ∈ Finset.range n, botCoord x (b, j + 1 + m) +
        botCoord x (b, j + 1 + n)) =
      (fun n : ℕ ↦ (4 : ℝ) ^ b * (x (b, j + 1 + n) - x (b, j))) :=
    funext (partial_sum_botCoord_recurrence x hb j)
  rw [heq_fn] at hlim_lhs
  have heq_lim := tendsto_nhds_unique hlim_lhs hlim_rhs
  simp only [add_zero, zero_sub, mul_neg] at heq_lim
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ b := pow_pos (by norm_num) b
  have hmul : (4 : ℝ) ^ b * x (b, j) =
      -(botCoord x (b, j) + 2 * ∑' m : ℕ, botCoord x (b, j + 1 + m)) := by linarith
  calc
    x (b, j) = ((4 : ℝ) ^ b)⁻¹ * ((4 : ℝ) ^ b * x (b, j)) := by
      rw [inv_mul_cancel_left₀ h4pos.ne']
    _ = -((4 : ℝ)⁻¹ ^ b) *
          (botCoord x (b, j) + 2 * ∑' m : ℕ, botCoord x (b, j + 1 + m)) := by
      rw [hmul, inv_pow, neg_mul, mul_neg]

/-- Block-sum identity `\eqref{eq:blocksum}`: for $x \in D$ and $b \ge 1$,
$\sum_{j \ge 0} (Ax)_{b,j} = 1 / |x_{0,0}|^b$. -/
theorem tsum_botCoord_block {x : SpaceX} (hx : x ∈ botDomain) {b : ℕ} (hb : b ≠ 0) :
    ∑' j : ℕ, botCoord x (b, j) = 1 / |x (0, 0)| ^ b := by
  have hsum : Summable (fun j : ℕ ↦ botCoord x (b, j)) := summable_botCoord_block hx b
  have hsplit : ∑' j : ℕ, botCoord x (b, j) =
      botCoord x (b, 0) + ∑' m : ℕ, botCoord x (b, 0 + 1 + m) := by
    have h0 := hsum.tsum_eq_zero_add
    have hshift : (∑' m : ℕ, botCoord x (b, m + 1)) =
        ∑' m : ℕ, botCoord x (b, 0 + 1 + m) := by
      refine tsum_congr fun m ↦ ?_
      refine congrArg (botCoord x) (Prod.ext rfl (by omega))
    rw [h0, hshift]
  have htail := x_eq_tail_botCoord hx hb 0
  have hstart := botCoord_block_zero x hb
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ b := pow_pos (by norm_num) b
  have htail' : (4 : ℝ) ^ b * x (b, 0) =
      -(botCoord x (b, 0) + 2 * ∑' m : ℕ, botCoord x (b, 0 + 1 + m)) := by
    have h1 : (4 : ℝ) ^ b * x (b, 0) =
        (4 : ℝ) ^ b * (-((4 : ℝ)⁻¹ ^ b) *
          (botCoord x (b, 0) + 2 * ∑' m : ℕ, botCoord x (b, 0 + 1 + m))) :=
      congrArg ((4 : ℝ) ^ b * ·) htail
    rw [inv_pow] at h1
    have h2 : (4 : ℝ) ^ b * (-((4 : ℝ) ^ b)⁻¹ *
        (botCoord x (b, 0) + 2 * ∑' m : ℕ, botCoord x (b, 0 + 1 + m))) =
        -(botCoord x (b, 0) + 2 * ∑' m : ℕ, botCoord x (b, 0 + 1 + m)) := by
      rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ h4pos.ne', one_mul]
    exact h1.trans h2
  have hdiv : (2 : ℝ) / |x (0, 0)| ^ b = 2 * (1 / |x (0, 0)| ^ b) := by ring
  linarith

/-- Dual norm lower bound `\eqref{eq:normbound}`: for $x \in D$,
$\|Ax\|_1 \ge |x_{0,0}| - 1 + \frac{1}{|x_{0,0}| - 1} \ge 2$. -/
theorem norm_botFunctional_ge (x : SpaceX) (hx : x ∈ botDomain) :
    2 ≤ |x (0, 0)| - 1 + 1 / (|x (0, 0)| - 1) ∧
      |x (0, 0)| - 1 + 1 / (|x (0, 0)| - 1) ≤ ‖botFunctional x hx‖ := by
  have hx1 : 1 < |x (0, 0)| := (mem_botDomain_iff.1 hx).1
  have hsub_pos : 0 < |x (0, 0)| - 1 := sub_pos.2 hx1
  refine ⟨?_, ?_⟩
  · have hsq : 0 ≤ (|x (0, 0)| - 1 - 1) ^ 2 := sq_nonneg _
    have hid : |x (0, 0)| - 1 + 1 / (|x (0, 0)| - 1) - 2 =
        (|x (0, 0)| - 1 - 1) ^ 2 / (|x (0, 0)| - 1) := by
      field_simp [hsub_pos.ne']
      ring
    have hnonneg : 0 ≤ |x (0, 0)| - 1 + 1 / (|x (0, 0)| - 1) - 2 := by
      rw [hid]
      exact div_nonneg hsq hsub_pos.le
    linarith
  · have habs_sum : Summable (fun i : Index ↦ |botCoord x i|) :=
      (mem_botDomain_iff_abs.1 hx).2
    have hprod_cond := (summable_prod_of_nonneg (f := fun i : Index ↦ |botCoord x i|)
      (fun _ ↦ abs_nonneg _)).1 habs_sum
    have houter : Summable (fun b : ℕ ↦ ∑' j : ℕ, |botCoord x (b, j)|) := hprod_cond.2
    have hiter : ∑' i : Index, |botCoord x i| =
        ∑' b : ℕ, ∑' j : ℕ, |botCoord x (b, j)| :=
      habs_sum.tsum_prod
    have h0_eq : |x (0, 0) - (SignType.sign (x (0, 0)) : ℝ)| = |x (0, 0)| - 1 := by
      rcases lt_trichotomy (x (0, 0)) 0 with hneg | hzero | hpos
      · have hs : (SignType.sign (x (0, 0)) : ℝ) = -1 := by
          rw [sign_neg hneg, SignType.coe_neg, SignType.coe_one]
        rw [abs_of_neg hneg] at hx1
        rw [hs, abs_of_neg hneg, abs_of_neg (by linarith)]
        ring
      · rw [hzero, abs_zero] at hx1
        linarith
      · have hs : (SignType.sign (x (0, 0)) : ℝ) = 1 := by
          rw [sign_pos hpos, SignType.coe_one]
        rw [abs_of_pos hpos] at hx1
        rw [hs, abs_of_pos hpos, abs_of_pos (by linarith)]
    have hb0 : ∑' j : ℕ, |botCoord x (0, j)| = |x (0, 0)| - 1 := by
      rw [(summable_abs_botCoord_block hx 0).tsum_eq_zero_add]
      have hrest : ∑' m : ℕ, |botCoord x (0, m + 1)| = 0 := by
        simp [botCoord_zero_of_ne_zero x (Nat.succ_ne_zero _)]
      rw [hrest, add_zero, botCoord_zero_zero, h0_eq]
    have hb_ge (b : ℕ) : (|x (0, 0)|⁻¹) ^ (b + 1) ≤ ∑' j : ℕ, |botCoord x (b + 1, j)| := by
      have h1 : (1 : ℝ) / |x (0, 0)| ^ (b + 1) = (|x (0, 0)|⁻¹) ^ (b + 1) := by
        rw [one_div, inv_pow]
      rw [← h1, ← tsum_botCoord_block hx (Nat.succ_ne_zero b)]
      exact (summable_botCoord_block hx (b + 1)).tsum_le_tsum
        (fun j ↦ le_abs_self _) (summable_abs_botCoord_block hx (b + 1))
    have hgeom_sum : Summable (fun b : ℕ ↦ (|x (0, 0)|⁻¹) ^ (b + 1)) :=
      (summable_geometric_of_lt_one (inv_nonneg.2 (abs_nonneg _))
        (inv_lt_one_of_one_lt₀ hx1)).comp_injective (add_left_injective 1)
    have hgeom_val : ∑' b : ℕ, (|x (0, 0)|⁻¹) ^ (b + 1) = 1 / (|x (0, 0)| - 1) := by
      have hshift : ∑' b : ℕ, (|x (0, 0)|⁻¹) ^ (b + 1) =
          |x (0, 0)|⁻¹ * ∑' b : ℕ, (|x (0, 0)|⁻¹) ^ b := by
        simp_rw [pow_succ']
        exact tsum_mul_left
      rw [hshift, tsum_geometric_of_lt_one (inv_nonneg.2 (abs_nonneg _))
        (inv_lt_one_of_one_lt₀ hx1)]
      have hne : |x (0, 0)| ≠ 0 := by linarith
      field_simp [hne, hsub_pos.ne']
    have htail_ge : 1 / (|x (0, 0)| - 1) ≤
        ∑' b : ℕ, ∑' j : ℕ, |botCoord x (b + 1, j)| := by
      rw [← hgeom_val]
      exact hgeom_sum.tsum_le_tsum hb_ge ((summable_nat_add_iff 1).2 houter)
    rw [norm_botFunctional_eq_tsum, hiter, houter.tsum_eq_zero_add, hb0]
    linarith

/-! ### Matrix Operators $T$ and $H$ (`\eqref{eq:matrixrelation}`–`\eqref{eq:matrix}`) -/

/-- Raw coordinate action of the upper-triangular Toeplitz matrix $T$ with $1$ on the diagonal
and $2$ strictly above the diagonal: $(Tq)_j = q_j + 2 \sum_{k > j} q_k$. -/
noncomputable def upperToeplitzTRaw (q : ℕ → ℝ) (j : ℕ) : ℝ :=
  q j + 2 * ∑' m : ℕ, q (j + 1 + m)

private lemma upperToeplitzTRaw_def (q : ℕ → ℝ) (j : ℕ) :
    upperToeplitzTRaw q j = q j + 2 * ∑' m : ℕ, q (j + 1 + m) := by rfl

private lemma summable_l1_abs (q : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun j : ℕ ↦ |(q j : ℝ)|) := by
  have h := lp.memℓp q
  rw [memℓp_gen_iff (by norm_num)] at h
  simpa only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using h

private lemma summable_l1_seq (q : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun j : ℕ ↦ (q j : ℝ)) :=
  summable_abs_iff.1 (summable_l1_abs q)

private lemma tendsto_tail_atTop_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑' m : ℕ, f (m + n)) atTop (𝓝 0) := by
  have hpart := hf.hasSum.tendsto_sum_nat
  have hconst : Tendsto (fun _ : ℕ ↦ ∑' k : ℕ, f k) atTop (𝓝 (∑' k : ℕ, f k)) :=
    tendsto_const_nhds
  have heq : (fun n : ℕ ↦ ∑' m : ℕ, f (m + n)) =
      (fun n : ℕ ↦ (∑' k : ℕ, f k) - ∑ k ∈ Finset.range n, f k) := by
    funext n
    linarith [hf.sum_add_tsum_nat_add n]
  rw [heq]
  simpa only [sub_self] using hconst.sub hpart

private lemma tendsto_upperToeplitzTRaw_atTop {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (upperToeplitzTRaw f) atTop (𝓝 0) := by
  have hq0 : Tendsto f atTop (𝓝 0) := hf.tendsto_atTop_zero
  have htail : Tendsto (fun j : ℕ ↦ ∑' m : ℕ, f (j + 1 + m)) atTop (𝓝 0) := by
    have h1 := tendsto_tail_atTop_of_summable hf
    have h2 : (fun j : ℕ ↦ ∑' m : ℕ, f (j + 1 + m)) =
        (fun n : ℕ ↦ ∑' m : ℕ, f (m + n)) ∘ (fun j : ℕ ↦ j + 1) := by
      funext j
      simp only [Function.comp_apply]
      exact tsum_congr fun m ↦ congrArg f (by omega)
    rw [h2]
    exact h1.comp (tendsto_add_atTop_nat 1)
  have hcomb : Tendsto (fun j : ℕ ↦ f j + 2 * ∑' m : ℕ, f (j + 1 + m))
      atTop (𝓝 (0 + 2 * 0)) :=
    hq0.add (tendsto_const_nhds.mul htail)
  rw [show upperToeplitzTRaw f =
      (fun j : ℕ ↦ f j + 2 * ∑' m : ℕ, f (j + 1 + m)) from
    funext (upperToeplitzTRaw_def f)]
  simpa only [add_zero, mul_zero] using hcomb

private lemma abs_upperToeplitzTRaw_le {f : ℕ → ℝ} (hf : Summable fun k ↦ |f k|) (j : ℕ) :
    |upperToeplitzTRaw f j| ≤ 2 * ∑' k : ℕ, |f k| := by
  rw [upperToeplitzTRaw_def]
  have hshift_norm : Summable (fun m : ℕ ↦ |f (j + 1 + m)|) := by
    have h := (summable_nat_add_iff (j + 1)).2 hf
    simpa only [Nat.add_comm _ (j + 1)] using h
  have htail_abs : |∑' m : ℕ, f (j + 1 + m)| ≤ ∑' m : ℕ, |f (j + 1 + m)| := by
    have hnorm1 : ‖∑' m : ℕ, f (j + 1 + m)‖ ≤ ∑' m : ℕ, ‖f (j + 1 + m)‖ :=
      norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hshift_norm)
    simp only [Real.norm_eq_abs] at hnorm1
    exact hnorm1
  have hsplit : ∑' k : ℕ, |f k| =
      ∑ k ∈ Finset.range (j + 1), |f k| + ∑' m : ℕ, |f (j + 1 + m)| := by
    have h := hf.sum_add_tsum_nat_add (j + 1)
    simpa only [Nat.add_comm _ (j + 1)] using h.symm
  have hqj_le' : |f j| ≤ ∑ k ∈ Finset.range (j + 1), |f k| :=
    Finset.single_le_sum (f := fun k ↦ |f k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_self j))
  set S₁ : ℝ := ∑ k ∈ Finset.range (j + 1), |f k|
  set S₂ : ℝ := ∑' m : ℕ, |f (j + 1 + m)|
  have hqj_le : |f j| ≤ S₁ := hqj_le'
  have htail_nonneg : 0 ≤ S₂ := tsum_nonneg fun _ ↦ abs_nonneg _
  have hfj_nonneg : 0 ≤ |f j| := abs_nonneg (f j)
  calc
    |f j + 2 * ∑' m : ℕ, f (j + 1 + m)| ≤
        |f j| + |2 * ∑' m : ℕ, f (j + 1 + m)| := abs_add_le _ _
    _ = |f j| + 2 * |∑' m : ℕ, f (j + 1 + m)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ |f j| + 2 * S₂ := by linarith
    _ ≤ 2 * (S₁ + S₂) := by linarith
    _ = 2 * ∑' k : ℕ, |f k| := by rw [← hsplit]

private noncomputable def upperToeplitzTLM : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] C₀(ℕ, ℝ) where
  toFun q := ZeroAtInftyContinuousMap.mkOfDiscrete
    (upperToeplitzTRaw (q : ℕ → ℝ))
    (Nat.cofinite_eq_atTop.symm ▸ tendsto_upperToeplitzTRaw_atTop (summable_l1_seq q))
  map_add' p q := by
    ext j
    rw [add_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
      ZeroAtInftyContinuousMap.coe_mkOfDiscrete, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
      upperToeplitzTRaw_def, upperToeplitzTRaw_def, upperToeplitzTRaw_def]
    simp only [lp.coeFn_add, Pi.add_apply]
    have hp : Summable (fun m : ℕ ↦ (p (j + 1 + m) : ℝ)) := by
      have h := (summable_nat_add_iff (j + 1)).2 (summable_l1_seq p)
      simpa only [Nat.add_comm _ (j + 1)] using h
    have hq : Summable (fun m : ℕ ↦ (q (j + 1 + m) : ℝ)) := by
      have h := (summable_nat_add_iff (j + 1)).2 (summable_l1_seq q)
      simpa only [Nat.add_comm _ (j + 1)] using h
    rw [hp.tsum_add hq]
    ring
  map_smul' c q := by
    ext j
    rw [RingHom.id_apply, smul_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
      ZeroAtInftyContinuousMap.coe_mkOfDiscrete, upperToeplitzTRaw_def, upperToeplitzTRaw_def]
    simp only [smul_eq_mul, lp.coeFn_smul, Pi.smul_apply, tsum_mul_left]
    ring

private lemma upperToeplitzTLM_apply (q : lp (fun _ : ℕ ↦ ℝ) 1) (j : ℕ) :
    upperToeplitzTLM q j = (q j : ℝ) + 2 * ∑' m : ℕ, (q (j + 1 + m) : ℝ) := by
  change ZeroAtInftyContinuousMap.mkOfDiscrete (upperToeplitzTRaw (q : ℕ → ℝ)) _ j = _
  rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  exact upperToeplitzTRaw_def (q : ℕ → ℝ) j

/-- The bounded linear operator $T : \ell^1(\mathbb{N}) \to c_0(\mathbb{N})$ given by the
upper-triangular Toeplitz matrix `\eqref{eq:matrix}` with $1$ on the diagonal and $2$ above. -/
noncomputable def upperToeplitzT : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] C₀(ℕ, ℝ) :=
  LinearMap.mkContinuous upperToeplitzTLM 2 fun q ↦
    (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun j ↦ by
      rw [Real.norm_eq_abs, upperToeplitzTLM_apply, ← upperToeplitzTRaw_def]
      have hq_norm : ∑' k : ℕ, |(q k : ℝ)| = ‖q‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num)]
        simp [Real.norm_eq_abs]
      exact (abs_upperToeplitzTRaw_le (summable_l1_abs q) j).trans (by rw [hq_norm])

/-- Coordinate evaluation of `upperToeplitzT`. -/
@[simp]
theorem upperToeplitzT_apply (q : lp (fun _ : ℕ ↦ ℝ) 1) (j : ℕ) :
    upperToeplitzT q j = (q j : ℝ) + 2 * ∑' m : ℕ, (q (j + 1 + m) : ℝ) := by
  unfold upperToeplitzT
  rw [LinearMap.mkContinuous_apply]
  exact upperToeplitzTLM_apply q j

/-- The operator norm of `upperToeplitzT` is $2$ (`\eqref{eq:matrix}`). -/
theorem norm_upperToeplitzT_eq_two : ‖upperToeplitzT‖ = 2 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (by norm_num) _) ?_
  let e1 : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 1 (1 : ℝ)
  have h1 : ‖upperToeplitzT e1‖ ≤ ‖upperToeplitzT‖ * ‖e1‖ :=
    upperToeplitzT.le_opNorm e1
  have hnorm_single : ‖e1‖ = 1 := by
    dsimp only [e1]
    rw [lp.norm_single (by norm_num), norm_one]
  have heval0 : upperToeplitzT e1 0 = 2 := by
    rw [upperToeplitzT_apply]
    have h0 : (e1 0 : ℝ) = 0 := by simp [e1, lp.single_apply]
    have htsum : ∑' m : ℕ, (e1 (0 + 1 + m) : ℝ) = 1 := by
      have hsingle : (fun m : ℕ ↦ (e1 (0 + 1 + m) : ℝ)) = Pi.single 0 (1 : ℝ) := by
        funext m
        cases m with
        | zero => simp [e1, lp.single_apply]
        | succ m => simp [e1, lp.single_apply]
      rw [hsingle, tsum_pi_single]
    rw [h0, htsum]
    norm_num
  have hle2 : 2 ≤ ‖upperToeplitzT e1‖ := by
    have h := ZeroAtInftyContinuousMap.norm_coe_le_norm (upperToeplitzT e1) 0
    rw [heval0, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  rw [hnorm_single, mul_one] at h1
  linarith

/-- Forward lower-triangular matrix operator $H$ on sequences (`Section 3`). -/
def lowerTriangularH (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  u j + 2 * ∑ k ∈ Finset.range j, (-1 : ℝ) ^ (j - k) * u k

/-- Matrix relation `\eqref{eq:matrixrelation}` on block $b \ge 1$ for $x \in D$. -/
theorem block_eq_neg_pow_upperToeplitzT {x : SpaceX} (hx : x ∈ botDomain) {b : ℕ} (hb : b ≠ 0) :
    let q : lp (fun _ : ℕ ↦ ℝ) 1 := ⟨fun j ↦ botCoord x (b, j),
      memℓp_gen (by
        simpa only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using
          summable_abs_botCoord_block hx b)⟩
    ∀ j : ℕ, x (b, j) = -((4 : ℝ)⁻¹ ^ b) * upperToeplitzT q j := by
  intro q j
  rw [upperToeplitzT_apply]
  exact x_eq_tail_botCoord hx hb j

/-- Forward block identity in terms of `lowerTriangularH`. -/
theorem botCoord_block_eq_lowerTriangularH (x : SpaceX) {b : ℕ} (hb : b ≠ 0) (j : ℕ) :
    botCoord x (b, j) =
      (4 : ℝ) ^ b * lowerTriangularH (fun k ↦ x (b, k)) j +
        2 * (-1 : ℝ) ^ j / |x (0, 0)| ^ b := by
  rw [botCoord_of_ne_zero x hb j, lowerTriangularH]

/-! ### Explicit Domain Examples -/

/-- Output coordinate formulas `\eqref{eq:examplevalues}` for `examplePoint t` when `1 < |t|`. -/
theorem botCoord_examplePoint {t : ℝ} (ht : 1 < |t|) (i : Index) :
    botCoord (examplePoint t) i =
      if i.1 = 0 then
        if i.2 = 0 then t - (SignType.sign t : ℝ) else 0
      else
        if i.2 = 0 then 1 / |t| ^ i.1 else 0 := by
  rcases i with ⟨b, j⟩
  by_cases hb : b = 0
  · subst hb
    by_cases hj : j = 0
    · subst hj
      rw [botCoord_zero_zero, examplePoint_zero_zero ht]
      simp
    · rw [botCoord_zero_of_ne_zero _ hj]
      simp [hj]
  · rw [botCoord_of_ne_zero _ hb j, examplePoint_zero_zero ht]
    have ht_ne : |t| ≠ 0 := by linarith
    have h4t_ne : (4 * |t|) ^ b ≠ 0 := pow_ne_zero b (by positivity)
    by_cases hj : j = 0
    · subst hj
      rw [examplePoint_of_ne_zero_zero ht hb]
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero, mul_one,
        hb, ↓reduceIte]
      rw [mul_pow]
      field_simp [ht_ne]
      ring
    · rw [examplePoint_of_ne_zero_of_ne_zero ht hb hj]
      have hsum_eq :
          (∑ k ∈ Finset.range j, (-1 : ℝ) ^ (j - k) * examplePoint t (b, k)) =
            (-1 : ℝ) ^ j * (-(1 / (4 * |t|) ^ b)) := by
        rw [Finset.sum_eq_single 0]
        · simp [examplePoint_of_ne_zero_zero ht hb]
        · intro k _ hk0
          rw [examplePoint_of_ne_zero_of_ne_zero ht hb hk0, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.2 (Nat.pos_of_ne_zero hj)))
      rw [hsum_eq]
      simp only [zero_add, hb, ↓reduceIte, hj]
      rw [mul_pow]
      field_simp [ht_ne]
      ring

/-- Every `examplePoint t` with `1 < |t|` belongs to `botDomain`. -/
theorem examplePoint_mem_botDomain {t : ℝ} (ht : 1 < |t|) :
    examplePoint t ∈ botDomain := by
  rw [mem_botDomain_iff_abs, examplePoint_zero_zero ht]
  refine ⟨ht, ?_⟩
  rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
  have hrow_zero : ∀ b : ℕ, ∀ m : ℕ, |botCoord (examplePoint t) (b, m + 1)| = 0 := by
    intro b m
    rw [botCoord_examplePoint ht (b, m + 1)]
    simp
  have hrow_sum (b : ℕ) : Summable (fun j : ℕ ↦ |botCoord (examplePoint t) (b, j)|) := by
    rw [← summable_nat_add_iff 1]
    simp only [hrow_zero b]
    exact summable_zero
  have hrow_tsum (b : ℕ) :
      ∑' j : ℕ, |botCoord (examplePoint t) (b, j)| = |botCoord (examplePoint t) (b, 0)| := by
    rw [(hrow_sum b).tsum_eq_zero_add]
    simp [hrow_zero b]
  refine ⟨hrow_sum, ?_⟩
  simp_rw [hrow_tsum]
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable (fun b : ℕ ↦ (|t|⁻¹) ^ (b + 1)) :=
    (summable_geometric_of_lt_one (inv_nonneg.2 (abs_nonneg t))
      (inv_lt_one_of_one_lt₀ ht)).comp_injective (add_left_injective 1)
  refine hgeom.congr fun b ↦ ?_
  rw [botCoord_examplePoint ht (b + 1, 0)]
  simp only [Nat.succ_ne_zero, ↓reduceIte, one_div, inv_pow,
    abs_of_nonneg (inv_nonneg.2 (pow_nonneg (abs_nonneg t) _))]

/-- The first-coordinate projection $\{x_{0,0} : x \in D\}$ equals $(-\infty, -1) \cup (1,
+\infty)$. -/
theorem firstCoord_image_botDomain :
    (fun x : SpaceX ↦ x (0, 0)) '' botDomain = Set.Iio (-1) ∪ Set.Ioi 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have h1 := lt_abs.1 (mem_botDomain_iff.1 hx).1
    rw [lt_neg, or_comm] at h1
    exact h1
  · intro ht
    have ht' : 1 < |t| := by
      rw [lt_abs, lt_neg, or_comm]
      exact ht
    exact ⟨examplePoint t, examplePoint_mem_botDomain ht', examplePoint_zero_zero ht'⟩

end Papers.arxiv_2609_13906
