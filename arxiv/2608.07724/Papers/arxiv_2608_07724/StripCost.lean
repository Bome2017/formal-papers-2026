module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioanna Evtushevskaya-Konovalova, Alexander
   Tiskin, "Communication-efficient parallel Bruhat decomposition", arXiv:2608.07724,
   https://arxiv.org/abs/2608.07724. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_07724.Defs
public import Papers.arxiv_2608_07724.BlockCost
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost Analysis of the Strip-Recursive Algorithm and Comparison (Sections 5.4 and 6)

This module formalizes Section 5.4 (cost analysis of the strip-recursive algorithm,
`main.tex:610-658`) and Section 6 (trade-off efficiency comparison with the block-recursive
algorithm, `main.tex:659-660`) of Evtushevskaya-Konovalova and Tiskin (`arXiv:2608.07724`).

## Main definitions

- `stripRec`: the binary strip-recursion recurrence $F(d + 1) = 2 F(d) + f(d + 1)$, $F(0) = g$
  (`main.tex:625-627`).
- `stripAlphaMin`, `stripAlphaMax`: trade-off thresholds $\alpha_{\min} = 1 / 2$ and
  $\alpha_{\max} = 2 / 3$ (`main.tex:649, 656`).
- `stripRecursiveBSPSchedule`: explicit recursive `BSPSchedule p` realizing the Section 5.3–5.4
  control flow (two sequential half-width recursive calls plus banded BSP updates on all $p$
  processors, with Lemma 3 base strip reductions at leaves).

## Main results

- `stripRec_eq_sum`: exact top-down unwinding of `stripRec` with exact $2^i$ call multiplicity at
  level $i$.
- `stripRecursive_cost_tradeoff`, `stripRecursive_cost_isBigO_mid`,
  `stripRecursive_cost_isBigO_high`: exact and `Asymptotics.IsBigO` work, communication, and
  synchronization bounds across $\alpha \in [1/2, 2/3]$ and $\alpha \ge 2/3$ (`main.tex:638-658`).
- `stripRecursiveBSPSchedule_totalWork_le`, `stripRecursiveBSPSchedule_totalComm_le`,
  `stripRecursiveBSPSchedule_supersteps_eq`: exact correspondence between the recursive
  `BSPSchedule` and `stripRec`.
- `strip_dominates_block_tradeoff`: Section 6 dominance theorem proving that at every matched
  communication exponent $\beta > 0$ (and at both endpoints $\alpha_{\min}$ and $\alpha_{\max}$),
  the strip-recursive algorithm achieves a strictly better communication-synchronization trade-off
  than the block-recursive algorithm (`main.tex:660`).
-/

public section

namespace Papers.arxiv_2608_07724

open Finset Asymptotics Filter

/-! ### Binary Strip Recurrence and Exact Unwinding (`main.tex:624-634`) -/

/-- Binary recurrence for the strip-recursive algorithm (`main.tex:625-627`):
$F(d + 1) = 2 F(d) + f(d + 1)$ with base leaf cost $F(0) = g$. Here `f j` denotes the
banded-multiplication update cost at recursion height `j` (strip width $m_j = 2^j n_0$). -/
def stripRec (d : ℕ) (f : ℕ → ℝ) (g : ℝ) : ℝ :=
  match d with
  | 0 => g
  | d + 1 => 2 * stripRec d f g + f (d + 1)

lemma stripRec_zero (f : ℕ → ℝ) (g : ℝ) : stripRec 0 f g = g := by
  rfl

lemma stripRec_succ (d : ℕ) (f : ℕ → ℝ) (g : ℝ) :
    stripRec (d + 1) f g = 2 * stripRec d f g + f (d + 1) := by
  rfl

/-- Exact top-down expansion of `stripRec` including the exact $2^i$ call multiplicity at
recursion depth $i$ below the root (with strip width $2^{d - i} n_0$). -/
theorem stripRec_eq_sum (d : ℕ) (f : ℕ → ℝ) (g : ℝ) :
    stripRec d f g =
      (∑ i ∈ Finset.range d, (2 : ℝ) ^ i * f (d - i)) + (2 : ℝ) ^ d * g := by
  induction d with
  | zero => simp [stripRec_zero]
  | succ d ih =>
    rw [stripRec_succ, ih, Finset.sum_range_succ' (fun i ↦ (2 : ℝ) ^ i * f (d + 1 - i)) d]
    have hmul : 2 * (∑ i ∈ Finset.range d, (2 : ℝ) ^ i * f (d - i)) =
        ∑ i ∈ Finset.range d, (2 : ℝ) ^ (i + 1) * f (d + 1 - (i + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : d + 1 - (i + 1) = d - i := by omega
      rw [hsub, pow_succ]
      ring
    simp only [pow_zero, one_mul, Nat.sub_zero]
    rw [← hmul, pow_succ]
    ring

lemma stripRec_nonneg {d : ℕ} {f : ℕ → ℝ} {g : ℝ}
    (hf : ∀ j, 0 ≤ f j) (hg : 0 ≤ g) : 0 ≤ stripRec d f g := by
  induction d with
  | zero => exact hg
  | succ d ih =>
    rw [stripRec_succ]
    linarith [hf (d + 1)]

/-! ### Exact Geometric Bounds and Trade-Off (`main.tex:636-658`) -/

/-- Optimal-work lower threshold for the strip-recursive algorithm (`main.tex:656`):
$\alpha_{\min} = 1 / 2$. -/
noncomputable def stripAlphaMin : ℝ :=
  1 / 2

/-- Communication-saturation upper threshold for the strip-recursive algorithm (`main.tex:649`):
$\alpha_{\max} = 2 / 3$. -/
noncomputable def stripAlphaMax : ℝ :=
  2 / 3

private lemma inv_cbrt_two_lt : (2 : ℝ) ^ (-(1 : ℝ) / 3) < 4 / 5 := by
  have h54 : (5 : ℝ) / 4 < (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have hcube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    by_contra hle
    push Not at hle
    have h3 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ ((5 : ℝ) / 4) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hpos.le hle 3
    rw [hcube] at h3
    norm_num at h3
  have hneg : -(1 : ℝ) / 3 = -((1 : ℝ) / 3) := by ring
  rw [hneg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 4 / 5)]
  linarith

/-- Exact synchronization solution (`main.tex:654`):
`stripRec d (fun _ ↦ 1) 1 = 2^(d + 1) - 1`. -/
theorem stripSyncTotal (d : ℕ) :
    stripRec d (fun _ ↦ 1) 1 = (2 : ℝ) ^ (d + 1) - 1 := by
  induction d with
  | zero => norm_num [stripRec_zero]
  | succ d ih =>
    rw [stripRec_succ, ih, pow_succ]
    ring

/-- Inner geometric bound for work (`main.tex:639-641`):
at depth $i$, $2^i$ calls of width $n / 2^i$ contribute $\frac{n^3}{p} \cdot (1/2)^i$, summing to
at most $2 n^3 / p$. -/
theorem stripWorkInnerSum_le {n p : ℝ} (hn : 0 ≤ n) (hp : 0 < p) (d : ℕ) :
    (∑ i ∈ Finset.range d, (2 : ℝ) ^ i * (((n / (2 : ℝ) ^ i) ^ 2 * n) / p)) ≤
      2 * (n ^ 3 / p) := by
  have hterm : ∀ i ∈ Finset.range d,
      (2 : ℝ) ^ i * (((n / (2 : ℝ) ^ i) ^ 2 * n) / p) =
        (n ^ 3 / p) * (1 / 2 : ℝ) ^ i := by
    intro i _
    have h2ne : ((2 : ℝ) ^ i) ≠ 0 := by positivity
    rw [div_pow, one_div, inv_pow]
    field_simp [h2ne, hp.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgeom : (∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d := by positivity
    have hdiv : ((1 / 2 : ℝ) ^ d - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ d := by ring
    linarith
  have hbase : 0 ≤ n ^ 3 / p := by positivity
  nlinarith

/-- Inner geometric bound for communication (`main.tex:643-647`):
at depth $i$, $2^i$ calls of width $n / 2^i$ contribute
$\frac{n^2}{p^{2/3}} \cdot (2^{-1/3})^i$, summing to at most $5 n^2 / p^{2/3}$. -/
theorem stripCommInnerSum_le {n p : ℝ} (hn : 0 ≤ n) (hp : 0 < p) (d : ℕ) :
    (∑ i ∈ Finset.range d,
      (2 : ℝ) ^ i * (((n / (2 : ℝ) ^ i) ^ ((4 : ℝ) / 3) * n ^ ((2 : ℝ) / 3)) /
        p ^ ((2 : ℝ) / 3))) ≤
      5 * (n ^ 2 / p ^ ((2 : ℝ) / 3)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hterm : ∀ i ∈ Finset.range d,
      (2 : ℝ) ^ i * (((n / (2 : ℝ) ^ i) ^ ((4 : ℝ) / 3) * n ^ ((2 : ℝ) / 3)) /
        p ^ ((2 : ℝ) / 3)) =
        (n ^ 2 / p ^ ((2 : ℝ) / 3)) * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ i := by
    intro i _
    have hn2 : n ^ ((4 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) = n ^ 2 := by
      rcases eq_or_lt_of_le hn with rfl | hn_pos
      · simp
      · rw [← Real.rpow_add hn_pos]
        norm_num
    have hdiv : (n / (2 : ℝ) ^ i) ^ ((4 : ℝ) / 3) =
        n ^ ((4 : ℝ) / 3) / ((2 : ℝ) ^ i) ^ ((4 : ℝ) / 3) :=
      Real.div_rpow hn (by positivity) _
    have h2pow : (2 : ℝ) ^ i / ((2 : ℝ) ^ i) ^ ((4 : ℝ) / 3) =
        ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ i := by
      rw [← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul h2pos.le,
        ← Real.rpow_sub h2pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 3)) i,
        ← Real.rpow_mul h2pos.le]
      congr 1
      ring
    rw [hdiv]
    have hden : ((2 : ℝ) ^ i) ^ ((4 : ℝ) / 3) ≠ 0 := by positivity
    have hpden : p ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
    calc (2 : ℝ) ^ i * (n ^ ((4 : ℝ) / 3) / ((2 : ℝ) ^ i) ^ ((4 : ℝ) / 3) *
            n ^ ((2 : ℝ) / 3) / p ^ ((2 : ℝ) / 3))
        = (n ^ ((4 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) / p ^ ((2 : ℝ) / 3)) *
            ((2 : ℝ) ^ i / ((2 : ℝ) ^ i) ^ ((4 : ℝ) / 3)) := by ring
      _ = (n ^ 2 / p ^ ((2 : ℝ) / 3)) * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ i := by rw [hn2, h2pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hlt : (2 : ℝ) ^ (-(1 : ℝ) / 3) < 4 / 5 := inv_cbrt_two_lt
  have hgeom : (∑ i ∈ Finset.range d, ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ i) ≤ 5 := by
    have hle : (∑ i ∈ Finset.range d, ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ i) ≤
        ∑ i ∈ Finset.range d, (4 / 5 : ℝ) ^ i :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by positivity) hlt.le i
    have h45 : (∑ i ∈ Finset.range d, (4 / 5 : ℝ) ^ i) ≤ 5 := by
      rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ d := by positivity
      have hdiv : ((4 / 5 : ℝ) ^ d - 1) / (4 / 5 - 1) = 5 - 5 * (4 / 5 : ℝ) ^ d := by ring
      linarith
    exact hle.trans h45
  have hbase : 0 ≤ n ^ 2 / p ^ ((2 : ℝ) / 3) := by positivity
  nlinarith

/-- **Section 5.4 Strip-Recursive Trade-Off Theorem** (`main.tex:638-658`):
for $n \ge 0$, $p \ge 1$, base strip width $n_0 = n / 2^d$, and depth $d$ satisfying
$p^\alpha \le 2^d \le 2 p^\alpha$:
- for $\alpha \ge \alpha_{\min} = 1 / 2$, total computation satisfies $W \le 3 n^3 / p$;
- for $\alpha \ge \alpha_{\max} = 2 / 3$, total communication satisfies $H \le 6 n^2 / p^{2/3}$;
- for $\alpha \le \alpha_{\max} = 2 / 3$, total communication satisfies $H \le 6 n^2 / p^\alpha$;
- total synchronization satisfies $S \le 4 p^\alpha$. -/
theorem stripRecursive_cost_tradeoff {n p α : ℝ} {d : ℕ}
    (hn : 0 ≤ n) (hp : 1 ≤ p)
    (hlo : p ^ α ≤ (2 : ℝ) ^ d) (hhi : (2 : ℝ) ^ d ≤ 2 * p ^ α) :
    let n₀ := n / (2 : ℝ) ^ d
    let W := stripRec d (fun j ↦ ((2 : ℝ) ^ j * n₀) ^ 2 * n / p) (n₀ ^ 3)
    let H := stripRec d
      (fun j ↦ ((2 : ℝ) ^ j * n₀) ^ ((4 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) / p ^ ((2 : ℝ) / 3))
      (n₀ ^ 2)
    let S := stripRec d (fun _ ↦ 1) 1
    (stripAlphaMin ≤ α → W ≤ 3 * (n ^ 3 / p)) ∧
    (stripAlphaMax ≤ α → H ≤ 6 * (n ^ 2 / p ^ ((2 : ℝ) / 3))) ∧
    (α ≤ stripAlphaMax → H ≤ 6 * (n ^ 2 / p ^ α)) ∧
    S ≤ 4 * p ^ α := by
  intro n₀ W H S
  have hp_pos : 0 < p := by linarith
  have hwidth : ∀ i ∈ Finset.range d, (2 : ℝ) ^ (d - i) * n₀ = n / (2 : ℝ) ^ i := by
    intro i hi
    have hi_le : i ≤ d := le_of_lt (Finset.mem_range.1 hi)
    have hsplit : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - i) * (2 : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    simp only [n₀, hsplit]
    have h1 : (2 : ℝ) ^ (d - i) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ i ≠ 0 := by positivity
    field_simp [h1, h2]
  have hW_leaf : (2 : ℝ) ^ d * n₀ ^ 3 ≤ n ^ 3 / p ^ (2 * α) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h2ne : (2 : ℝ) ^ d ≠ 0 := h2pos.ne'
    have heq : (2 : ℝ) ^ d * n₀ ^ 3 = n ^ 3 / ((2 : ℝ) ^ d) ^ 2 := by
      simp only [n₀, div_pow]
      field_simp [h2ne]
    rw [heq]
    have hsq : p ^ (2 * α) ≤ ((2 : ℝ) ^ d) ^ 2 := by
      have h1 : (p ^ α) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ d) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hlo 2
      have h2 : (p ^ α) ^ (2 : ℕ) = p ^ (2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm]; norm_num
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have hH_leaf : (2 : ℝ) ^ d * n₀ ^ 2 ≤ n ^ 2 / p ^ α := by
    have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    have heq : (2 : ℝ) ^ d * n₀ ^ 2 = n ^ 2 / (2 : ℝ) ^ d := by
      simp only [n₀, div_pow]
      field_simp [h2ne]
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
  have hW_sum : W ≤ 2 * (n ^ 3 / p) + n ^ 3 / p ^ (2 * α) := by
    rw [show W = _ from stripRec_eq_sum d _ _]
    have hinner : (∑ i ∈ Finset.range d,
        (2 : ℝ) ^ i * (((2 : ℝ) ^ (d - i) * n₀) ^ 2 * n / p)) =
        ∑ i ∈ Finset.range d, (2 : ℝ) ^ i * (((n / (2 : ℝ) ^ i) ^ 2 * n) / p) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hwidth i hi]
    rw [hinner]
    linarith [stripWorkInnerSum_le hn hp_pos d]
  have hH_sum : H ≤ 5 * (n ^ 2 / p ^ ((2 : ℝ) / 3)) + n ^ 2 / p ^ α := by
    rw [show H = _ from stripRec_eq_sum d _ _]
    have hinner : (∑ i ∈ Finset.range d,
        (2 : ℝ) ^ i * (((2 : ℝ) ^ (d - i) * n₀) ^ ((4 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) /
          p ^ ((2 : ℝ) / 3))) =
        ∑ i ∈ Finset.range d, (2 : ℝ) ^ i * (((n / (2 : ℝ) ^ i) ^ ((4 : ℝ) / 3) *
          n ^ ((2 : ℝ) / 3)) / p ^ ((2 : ℝ) / 3)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hwidth i hi]
    rw [hinner]
    linarith [stripCommInnerSum_le hn hp_pos d]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hα
    have h2α : (1 : ℝ) ≤ 2 * α := by unfold stripAlphaMin at hα; linarith
    have hp_le : p ≤ p ^ (2 * α) := by simpa using Real.rpow_le_rpow_of_exponent_le hp h2α
    have hdiv : n ^ 3 / p ^ (2 * α) ≤ n ^ 3 / p :=
      div_le_div_of_nonneg_left (by positivity) hp_pos hp_le
    linarith
  · intro hα
    have hα' : (2 : ℝ) / 3 ≤ α := by unfold stripAlphaMax at hα; linarith
    have hp_le : p ^ ((2 : ℝ) / 3) ≤ p ^ α := Real.rpow_le_rpow_of_exponent_le hp hα'
    have hdiv : n ^ 2 / p ^ α ≤ n ^ 2 / p ^ ((2 : ℝ) / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hp_le
    linarith
  · intro hα
    have hα' : α ≤ (2 : ℝ) / 3 := by unfold stripAlphaMax at hα; linarith
    have hp_le : p ^ α ≤ p ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hp hα'
    have hdiv : n ^ 2 / p ^ ((2 : ℝ) / 3) ≤ n ^ 2 / p ^ α :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hp_le
    linarith
  · rw [show S = (2 : ℝ) ^ (d + 1) - 1 from stripSyncTotal d, pow_succ]
    linarith

/-- Asymptotic `IsBigO` summary of Section 5.4 (`main.tex:638-658`) in the trade-off regime
$1 / 2 \le \alpha \le 2 / 3$. -/
theorem stripRecursive_cost_isBigO_mid (α : ℝ)
    (hα_lo : stripAlphaMin ≤ α) (hα_hi : α ≤ stripAlphaMax) :
    let D := { x : ℝ × ℝ × ℕ //
      0 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.2.1 ^ α ≤ (2 : ℝ) ^ x.2.2 ∧
      (2 : ℝ) ^ x.2.2 ≤ 2 * x.2.1 ^ α }
    ((fun x : D ↦ stripRec x.1.2.2
        (fun j ↦ ((2 : ℝ) ^ j * (x.1.1 / (2 : ℝ) ^ x.1.2.2)) ^ 2 * x.1.1 / x.1.2.1)
        ((x.1.1 / (2 : ℝ) ^ x.1.2.2) ^ 3)) =O[⊤]
      (fun x : D ↦ x.1.1 ^ 3 / x.1.2.1)) ∧
    ((fun x : D ↦ stripRec x.1.2.2
        (fun j ↦ ((2 : ℝ) ^ j * (x.1.1 / (2 : ℝ) ^ x.1.2.2)) ^ ((4 : ℝ) / 3) *
          x.1.1 ^ ((2 : ℝ) / 3) / x.1.2.1 ^ ((2 : ℝ) / 3))
        ((x.1.1 / (2 : ℝ) ^ x.1.2.2) ^ 2)) =O[⊤]
      (fun x : D ↦ x.1.1 ^ 2 / x.1.2.1 ^ α)) ∧
    ((fun x : D ↦ stripRec x.1.2.2 (fun _ ↦ 1) 1) =O[⊤]
      (fun x : D ↦ x.1.2.1 ^ α)) := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 3 (Filter.eventually_top.2 fun x ↦ ?_)
    have hn := x.2.1
    have hp : 0 < x.1.2.1 := by linarith [x.2.2.1]
    have hnn : 0 ≤ stripRec x.1.2.2
        (fun j ↦ ((2 : ℝ) ^ j * (x.1.1 / (2 : ℝ) ^ x.1.2.2)) ^ 2 * x.1.1 / x.1.2.1)
        ((x.1.1 / (2 : ℝ) ^ x.1.2.2) ^ 3) :=
      stripRec_nonneg (fun _ ↦ by positivity) (by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (stripRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).1 hα_lo
  · refine Asymptotics.IsBigO.of_bound 6 (Filter.eventually_top.2 fun x ↦ ?_)
    have hn := x.2.1
    have hp : 0 < x.1.2.1 := by linarith [x.2.2.1]
    have hnn : 0 ≤ stripRec x.1.2.2
        (fun j ↦ ((2 : ℝ) ^ j * (x.1.1 / (2 : ℝ) ^ x.1.2.2)) ^ ((4 : ℝ) / 3) *
          x.1.1 ^ ((2 : ℝ) / 3) / x.1.2.1 ^ ((2 : ℝ) / 3))
        ((x.1.1 / (2 : ℝ) ^ x.1.2.2) ^ 2) :=
      stripRec_nonneg (fun _ ↦ by positivity) (by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (stripRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2.2.1 hα_hi
  · refine Asymptotics.IsBigO.of_bound 4 (Filter.eventually_top.2 fun x ↦ ?_)
    have hp : 0 < x.1.2.1 := by linarith [x.2.2.1]
    have hnn : 0 ≤ stripRec x.1.2.2 (fun _ ↦ 1) 1 :=
      stripRec_nonneg (fun _ ↦ by positivity) (by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (stripRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2.2.2

/-- Asymptotic `IsBigO` summary of Section 5.4 (`main.tex:638-658`) in the communication-optimal
regime $\alpha \ge 2 / 3$. -/
theorem stripRecursive_cost_isBigO_high (α : ℝ) (hα_hi : stripAlphaMax ≤ α) :
    let D := { x : ℝ × ℝ × ℕ //
      0 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ x.2.1 ^ α ≤ (2 : ℝ) ^ x.2.2 ∧
      (2 : ℝ) ^ x.2.2 ≤ 2 * x.2.1 ^ α }
    ((fun x : D ↦ stripRec x.1.2.2
        (fun j ↦ ((2 : ℝ) ^ j * (x.1.1 / (2 : ℝ) ^ x.1.2.2)) ^ 2 * x.1.1 / x.1.2.1)
        ((x.1.1 / (2 : ℝ) ^ x.1.2.2) ^ 3)) =O[⊤]
      (fun x : D ↦ x.1.1 ^ 3 / x.1.2.1)) ∧
    ((fun x : D ↦ stripRec x.1.2.2
        (fun j ↦ ((2 : ℝ) ^ j * (x.1.1 / (2 : ℝ) ^ x.1.2.2)) ^ ((4 : ℝ) / 3) *
          x.1.1 ^ ((2 : ℝ) / 3) / x.1.2.1 ^ ((2 : ℝ) / 3))
        ((x.1.1 / (2 : ℝ) ^ x.1.2.2) ^ 2)) =O[⊤]
      (fun x : D ↦ x.1.1 ^ 2 / x.1.2.1 ^ ((2 : ℝ) / 3))) ∧
    ((fun x : D ↦ stripRec x.1.2.2 (fun _ ↦ 1) 1) =O[⊤]
      (fun x : D ↦ x.1.2.1 ^ α)) := by
  intro D
  have hα_lo : stripAlphaMin ≤ α := by
    unfold stripAlphaMin
    unfold stripAlphaMax at hα_hi
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 3 (Filter.eventually_top.2 fun x ↦ ?_)
    have hn := x.2.1
    have hp : 0 < x.1.2.1 := by linarith [x.2.2.1]
    have hnn : 0 ≤ stripRec x.1.2.2
        (fun j ↦ ((2 : ℝ) ^ j * (x.1.1 / (2 : ℝ) ^ x.1.2.2)) ^ 2 * x.1.1 / x.1.2.1)
        ((x.1.1 / (2 : ℝ) ^ x.1.2.2) ^ 3) :=
      stripRec_nonneg (fun _ ↦ by positivity) (by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (stripRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).1 hα_lo
  · refine Asymptotics.IsBigO.of_bound 6 (Filter.eventually_top.2 fun x ↦ ?_)
    have hn := x.2.1
    have hp : 0 < x.1.2.1 := by linarith [x.2.2.1]
    have hnn : 0 ≤ stripRec x.1.2.2
        (fun j ↦ ((2 : ℝ) ^ j * (x.1.1 / (2 : ℝ) ^ x.1.2.2)) ^ ((4 : ℝ) / 3) *
          x.1.1 ^ ((2 : ℝ) / 3) / x.1.2.1 ^ ((2 : ℝ) / 3))
        ((x.1.1 / (2 : ℝ) ^ x.1.2.2) ^ 2) :=
      stripRec_nonneg (fun _ ↦ by positivity) (by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (stripRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2.1 hα_hi
  · refine Asymptotics.IsBigO.of_bound 4 (Filter.eventually_top.2 fun x ↦ ?_)
    have hp : 0 < x.1.2.1 := by linarith [x.2.2.1]
    have hnn : 0 ≤ stripRec x.1.2.2 (fun _ ↦ 1) 1 :=
      stripRec_nonneg (fun _ ↦ by positivity) (by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (stripRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2.2.2

/-! ### Recursive `BSPSchedule` Realization (`main.tex:612-634`) -/

/-- Explicit recursive `BSPSchedule p` implementing the Section 5.3–5.4 strip-recursive control
flow on $p$ processors for recursion height $d$, base strip width $n_0 \ge 0$, and matrix size
$n \ge 0$: leaves run Lemma 3 ($c_W n_0^3$ work, $c_H n_0^2$ comm, $1$ superstep), while height
$j + 1$ executes two sequential recursive calls of height $j$ plus one banded BSP update step
(Lemma 2 + Lemma 4) of cost $c_W m_{j+1}^2 n / p$ and $c_H m_{j+1}^{4/3} n^{2/3} / p^{2/3}$. -/
@[expose] noncomputable def stripRecursiveBSPSchedule (cW cH : ℝ) (hcW : 0 ≤ cW) (hcH : 0 ≤ cH)
    (n₀ n : ℝ) (hn₀ : 0 ≤ n₀) (hn : 0 ≤ n) (p : ℕ) (hp : 0 < p) : ℕ → BSPSchedule p
  | 0 =>
      BSPSchedule.single p
        (fun _ ↦ cW * n₀ ^ 3)
        (fun _ ↦ cH * n₀ ^ 2)
        (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)
  | j + 1 =>
      let sub := stripRecursiveBSPSchedule cW cH hcW hcH n₀ n hn₀ hn p hp j
      let m := (2 : ℝ) ^ (j + 1) * n₀
      let supd := BSPSchedule.single p
        (fun _ ↦ cW * (m ^ 2 * n / (p : ℝ)))
        (fun _ ↦ cH * (m ^ ((4 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) / (p : ℝ) ^ ((2 : ℝ) / 3)))
        (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)
      (sub.append sub).append supd

private lemma strip_totalWork_single {p : ℕ} (hp : 0 < p) (w h : ℝ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (BSPSchedule.single p (fun _ ↦ w) (fun _ ↦ h) (fun _ ↦ hw) (fun _ ↦ hh)).totalWork hp = w := by
  let s := BSPSchedule.single p (fun _ ↦ w) (fun _ ↦ h) (fun _ ↦ hw) (fun _ ↦ hh)
  have hsum : s.totalWork hp = s.stepWork hp ⟨0, Nat.zero_lt_one⟩ :=
    (BSPSchedule.totalWork_eq_sum hp s).trans
      (Fin.sum_univ_one (f := fun k : Fin 1 ↦ s.stepWork hp k))
  rw [hsum]
  exact le_antisymm
    (BSPSchedule.stepWork_le hp s ⟨0, Nat.zero_lt_one⟩ fun _ ↦ le_rfl)
    (BSPSchedule.le_stepWork hp s ⟨0, Nat.zero_lt_one⟩ ⟨0, hp⟩)

private lemma strip_totalComm_single {p : ℕ} (hp : 0 < p) (w h : ℝ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (BSPSchedule.single p (fun _ ↦ w) (fun _ ↦ h) (fun _ ↦ hw) (fun _ ↦ hh)).totalComm hp = h := by
  let s := BSPSchedule.single p (fun _ ↦ w) (fun _ ↦ h) (fun _ ↦ hw) (fun _ ↦ hh)
  have hsum : s.totalComm hp = s.stepComm hp ⟨0, Nat.zero_lt_one⟩ :=
    (BSPSchedule.totalComm_eq_sum hp s).trans
      (Fin.sum_univ_one (f := fun k : Fin 1 ↦ s.stepComm hp k))
  rw [hsum]
  exact le_antisymm
    (BSPSchedule.stepComm_le hp s ⟨0, Nat.zero_lt_one⟩ fun _ ↦ le_rfl)
    (BSPSchedule.le_stepComm hp s ⟨0, Nat.zero_lt_one⟩ ⟨0, hp⟩)

/-- Exact total work of `stripRecursiveBSPSchedule` matches `cW` times `stripRec`. -/
theorem stripRecursiveBSPSchedule_totalWork_eq (cW cH : ℝ) (hcW : 0 ≤ cW) (hcH : 0 ≤ cH)
    (n₀ n : ℝ) (hn₀ : 0 ≤ n₀) (hn : 0 ≤ n) (p : ℕ) (hp : 0 < p) (d : ℕ) :
    (stripRecursiveBSPSchedule cW cH hcW hcH n₀ n hn₀ hn p hp d).totalWork hp =
      cW * stripRec d (fun j ↦ ((2 : ℝ) ^ j * n₀) ^ 2 * n / (p : ℝ)) (n₀ ^ 3) := by
  induction d with
  | zero =>
    simp only [stripRecursiveBSPSchedule, stripRec_zero]
    exact strip_totalWork_single hp _ _ _ _
  | succ j ih =>
    simp only [stripRecursiveBSPSchedule, BSPSchedule.totalWork_append]
    rw [ih, strip_totalWork_single, stripRec_succ]
    ring

/-- Exact total communication of `stripRecursiveBSPSchedule` matches `cH` times `stripRec`. -/
theorem stripRecursiveBSPSchedule_totalComm_eq (cW cH : ℝ) (hcW : 0 ≤ cW) (hcH : 0 ≤ cH)
    (n₀ n : ℝ) (hn₀ : 0 ≤ n₀) (hn : 0 ≤ n) (p : ℕ) (hp : 0 < p) (d : ℕ) :
    (stripRecursiveBSPSchedule cW cH hcW hcH n₀ n hn₀ hn p hp d).totalComm hp =
      cH * stripRec d
        (fun j ↦ ((2 : ℝ) ^ j * n₀) ^ ((4 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) /
          (p : ℝ) ^ ((2 : ℝ) / 3))
        (n₀ ^ 2) := by
  induction d with
  | zero =>
    simp only [stripRecursiveBSPSchedule, stripRec_zero]
    exact strip_totalComm_single hp _ _ _ _
  | succ j ih =>
    simp only [stripRecursiveBSPSchedule, BSPSchedule.totalComm_append]
    rw [ih, strip_totalComm_single, stripRec_succ]
    ring

/-- Exact superstep count of `stripRecursiveBSPSchedule` equals `stripRec d 1 1 = 2^(d+1) - 1`. -/
theorem stripRecursiveBSPSchedule_supersteps_eq (cW cH : ℝ) (hcW : 0 ≤ cW) (hcH : 0 ≤ cH)
    (n₀ n : ℝ) (hn₀ : 0 ≤ n₀) (hn : 0 ≤ n) (p : ℕ) (hp : 0 < p) (d : ℕ) :
    ((stripRecursiveBSPSchedule cW cH hcW hcH n₀ n hn₀ hn p hp d).supersteps : ℝ) =
      stripRec d (fun _ ↦ 1) 1 := by
  induction d with
  | zero =>
    simp [stripRecursiveBSPSchedule, BSPSchedule.supersteps_single, stripRec_zero]
  | succ j ih =>
    simp only [stripRecursiveBSPSchedule, BSPSchedule.supersteps_append,
      BSPSchedule.supersteps_single]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ih, stripRec_succ]
    ring

/-! ### Section 6: Strict Trade-Off Dominance Comparison (`main.tex:659-660`) -/

/-- Synchronization exponent of the strip-recursive algorithm achieving communication
$H = O(n^2 / p^\beta)$: $s_{\mathrm{strip}}(\beta) = \beta$. -/
def stripSyncExp (β : ℝ) : ℝ :=
  β

/-- Synchronization exponent of the block-recursive algorithm achieving communication
$H = O(n^2 / p^\beta)$ (at $\alpha = \beta / (2 - \log_2 3)$):
$s_{\mathrm{block}}(\beta) = \beta \cdot \frac{\log_2 3}{2 - \log_2 3}$. -/
noncomputable def blockSyncExp (β : ℝ) : ℝ :=
  β * (Real.logb 2 3 / (2 - Real.logb 2 3))

/-- **Section 6 Trade-Off Dominance Theorem** (`main.tex:659-660`):
the strip-recursive algorithm strictly dominates the block-recursive algorithm across the entire
communication-synchronization trade-off:
1. For every communication exponent $\beta > 0$,
   $s_{\mathrm{strip}}(\beta) = \beta < \frac{19}{5} \beta < s_{\mathrm{block}}(\beta)$
   (over $3.8\times$ smaller synchronization exponent), so
   $p^{s_{\mathrm{strip}}(\beta)} < p^{s_{\mathrm{block}}(\beta)}$ for all $p > 1$.
2. At the communication-optimal endpoint $\beta = 2 / 3$ ($\alpha = \alpha_{\max}$),
   $s_{\mathrm{strip}}(2 / 3) = 2 / 3 < 38 / 15 < \alpha_{\max}^{\mathrm{block}} \log_2 3$.
3. At the work-optimal lower endpoints ($\alpha_{\min}$), the strip-recursive algorithm strictly
   dominates in communication exponent ($1 / 2 > \alpha_{\min}^{\mathrm{block}} (2 - \log_2 3)$)
   and synchronization exponent ($1 / 2 < \alpha_{\min}^{\mathrm{block}} \log_2 3$). -/
theorem strip_dominates_block_tradeoff :
    (∀ β : ℝ, 0 < β → stripSyncExp β < (19 / 5 : ℝ) * β ∧ (19 / 5 : ℝ) * β < blockSyncExp β) ∧
    (∀ β p : ℝ, 0 < β → 1 < p → p ^ stripSyncExp β < p ^ blockSyncExp β) ∧
    (stripAlphaMax < (38 : ℝ) / 15 ∧ (38 : ℝ) / 15 < blockAlphaMax * Real.logb 2 3) ∧
    (blockAlphaMin * (2 - Real.logb 2 3) < stripAlphaMin ∧
      stripAlphaMin < blockAlphaMin * Real.logb 2 3) := by
  obtain ⟨hlo, hhi⟩ := logb_two_three_bounds
  have h2l : 0 < 2 - Real.logb 2 3 := by linarith
  have h3l : 0 < 3 - Real.logb 2 3 := by linarith
  have hratio : (19 / 5 : ℝ) < Real.logb 2 3 / (2 - Real.logb 2 3) := by
    rw [div_lt_div_iff₀ (by norm_num) h2l]
    linarith
  have h1 : ∀ β : ℝ, 0 < β →
      stripSyncExp β < (19 / 5 : ℝ) * β ∧ (19 / 5 : ℝ) * β < blockSyncExp β := by
    intro β hβ
    unfold stripSyncExp blockSyncExp
    refine ⟨by linarith, ?_⟩
    nlinarith
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro β p hβ hp
    have hlt : stripSyncExp β < blockSyncExp β := (h1 β hβ).1.trans (h1 β hβ).2
    exact Real.rpow_lt_rpow_of_exponent_lt hp hlt
  · refine ⟨by unfold stripAlphaMax; norm_num, ?_⟩
    rw [blockAlphaMax_eq]
    have hmul : 2 / (3 * (2 - Real.logb 2 3)) * Real.logb 2 3 =
        (2 / 3 : ℝ) * (Real.logb 2 3 / (2 - Real.logb 2 3)) := by field_simp [h2l.ne']
    rw [hmul]
    linarith
  · rw [blockAlphaMin_eq]
    unfold stripAlphaMin
    constructor
    · rw [one_div_mul_eq_div, div_lt_div_iff₀ h3l (by norm_num)]
      linarith
    · rw [one_div_mul_eq_div, div_lt_div_iff₀ (by norm_num) h3l]
      linarith

/-- Non-degenerate witness verifying `stripRecursive_cost_tradeoff`,
`stripRecursiveBSPSchedule`, and `strip_dominates_block_tradeoff` at concrete parameters
($n = 2^{12}$, $p = 64$, $d = 4$, $\alpha = 2 / 3$). -/
theorem witness_stripCost_nondegenerate :
    let sched := stripRecursiveBSPSchedule 12 12 (by norm_num) (by norm_num)
      ((2 : ℝ) ^ (12 : ℕ) / (2 : ℝ) ^ (4 : ℕ)) ((2 : ℝ) ^ (12 : ℕ))
      (by positivity) (by positivity) 64 (by norm_num) 4
    sched.supersteps = 31 ∧
    sched.totalWork (by norm_num) ≤ 36 * (((2 : ℝ) ^ (12 : ℕ)) ^ 3 / (64 : ℝ)) ∧
    sched.totalComm (by norm_num) ≤ 72 * (((2 : ℝ) ^ (12 : ℕ)) ^ 2 / (64 : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (64 : ℝ) ^ stripSyncExp ((2 : ℝ) / 3) < (64 : ℝ) ^ blockSyncExp ((2 : ℝ) / 3) := by
  intro sched
  have hS : (sched.supersteps : ℝ) = (2 : ℝ) ^ 5 - 1 := by
    rw [stripRecursiveBSPSchedule_supersteps_eq, stripSyncTotal]
  have hS_nat : sched.supersteps = 31 := by
    have hval : (2 : ℝ) ^ 5 - 1 = 31 := by norm_num
    have : (sched.supersteps : ℝ) = (31 : ℝ) := by linarith
    exact_mod_cast this
  have h64 : (64 : ℝ) ^ ((2 : ℝ) / 3) = 16 := by
    have h4 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast (4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlo : (64 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (4 : ℕ) := by rw [h64]; norm_num
  have hhi : (2 : ℝ) ^ (4 : ℕ) ≤ 2 * (64 : ℝ) ^ ((2 : ℝ) / 3) := by rw [h64]; norm_num
  have htr := stripRecursive_cost_tradeoff (n := (2 : ℝ) ^ (12 : ℕ)) (p := 64)
    (α := (2 : ℝ) / 3) (d := 4) (by positivity) (by norm_num) hlo hhi
  have hW := stripRecursiveBSPSchedule_totalWork_eq 12 12 (by norm_num) (by norm_num)
    ((2 : ℝ) ^ (12 : ℕ) / (2 : ℝ) ^ (4 : ℕ)) ((2 : ℝ) ^ (12 : ℕ))
    (by positivity) (by positivity) 64 (by norm_num) 4
  have hH := stripRecursiveBSPSchedule_totalComm_eq 12 12 (by norm_num) (by norm_num)
    ((2 : ℝ) ^ (12 : ℕ) / (2 : ℝ) ^ (4 : ℕ)) ((2 : ℝ) ^ (12 : ℕ))
    (by positivity) (by positivity) 64 (by norm_num) 4
  have hWle := htr.1 (by unfold stripAlphaMin; norm_num)
  have hHle := htr.2.1 (by unfold stripAlphaMax; norm_num)
  have hdom := strip_dominates_block_tradeoff.2.1 ((2 : ℝ) / 3) 64 (by norm_num) (by norm_num)
  refine ⟨hS_nat, ?_, ?_, hdom⟩
  · have hW' : sched.totalWork (by norm_num) =
        12 * stripRec 4 (fun j ↦ ((2 : ℝ) ^ j * ((2 : ℝ) ^ (12 : ℕ) / (2 : ℝ) ^ (4 : ℕ))) ^ 2 *
          (2 : ℝ) ^ (12 : ℕ) / (64 : ℝ)) (((2 : ℝ) ^ (12 : ℕ) / (2 : ℝ) ^ (4 : ℕ)) ^ 3) := by
      simpa [sched] using hW
    rw [hW']
    linarith
  · have hH' : sched.totalComm (by norm_num) =
        12 * stripRec 4 (fun j ↦ ((2 : ℝ) ^ j * ((2 : ℝ) ^ (12 : ℕ) / (2 : ℝ) ^ (4 : ℕ))) ^
          ((4 : ℝ) / 3) * ((2 : ℝ) ^ (12 : ℕ)) ^ ((2 : ℝ) / 3) / (64 : ℝ) ^ ((2 : ℝ) / 3))
          (((2 : ℝ) ^ (12 : ℕ) / (2 : ℝ) ^ (4 : ℕ)) ^ 2) := by
      simpa [sched] using hH
    rw [hH']
    linarith

end Papers.arxiv_2608_07724
