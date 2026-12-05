module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Mao, "A simple and practical
   $o(\sqrt{n})$-time algorithm for shortest paths in power law graphs", arXiv:2608.19538,
   https://arxiv.org/abs/2608.19538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2608_19538.ChungLu
public import Papers.arxiv_2608_19538.CoreDiameter
public import Papers.arxiv_2608_19538.PBSAlgorithm
public import Papers.arxiv_2608_19538.PowerLaw

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Refutations of Theorems 1.1–1.2 and Section 4 Analytic Inequalities

This module proves, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on the canonical Chung–Lu power-law family `canonicalPowerLawFamily` (inhabiting
all standing hypotheses of Section 2, `canonicalPowerLaw_nonvacuity`), that **Theorem 1.1**
(`\label{theo:main}`, `main.tex`, lines 497–499) and
**Theorem 1.2** (`\label{theo:preproc}`, lines 502–504) are false as stated, and also refutes
the intermediate analytic inequalities in Sections 4.1–4.2 (lines 744, 826, 839–841).

## Main results

1. **Section 4.1–4.2 analytic disproofs**:
   - `Papers.arxiv_2608_19538.powerLaw_expectedDegree_unbounded` and
     `powerLaw_expectedDegree_exceeds_pi_sq_div_six`: the power-law expected degree
     $\sum_{k \ge 1} k^{1-\beta} / \sum_{k \ge 1} k^{-\beta}$ is unbounded as $\beta \to 2^+$
     and exceeds $\pi^2 / 6$ (refuting line 744).
   - `Papers.arxiv_2608_19538.one_sub_exp_neg_lt` and `three_fourths_mul_gt_one`:
     $1 - e^{-x} < x$ for all $x > 0$ and $\frac{3}{4} d > 1$ for $d > \frac{4}{3}$
     (refuting line 826).
   - `Papers.arxiv_2608_19538.pruning_volume_product_le_one_sixteenth` and
     `pruning_volume_product_lt_one_sixteenth`: when $\mathrm{Vol}(A) \ge \frac{3}{4}
     \mathrm{Vol}(A \cup B)$, $\frac{\mathrm{Vol}(B)}{\mathrm{Vol}(A\cup B)}
     (1 - \frac{\mathrm{Vol}(A)}{\mathrm{Vol}(A\cup B)}) \le \frac{1}{16}$ (strict when $>$),
     opposite to lines 839–841.
2. **Disconnected-pair refutations of Theorems 1.1 and 1.2**:
   - `Papers.arxiv_2608_19538.theo_main_disproof_disconnected` ($\beta \in (2, 3)$) and
     `theo_preproc_disproof_disconnected` ($\beta \in [2, 3)$): for $s = 0$ ($w_0 = 1$) and any
     $t \neq 0$, $\Pr(\neg G.\mathrm{Reachable}\, s\, t) \ge e^{-2}$ for all $n \ge 4$, so no
     algorithm returns an $s$–$t$ path with high probability.
3. **Connected-core runtime refutations of Theorems 1.1 and 1.2**:
   - `Papers.arxiv_2608_19538.theo_main_disproof_runtime_connected` and
     `theo_main_disproof_expected_runtime` ($\beta \in (2, 3)$): explicit core vertices
     $s_n \neq t_n$ connected inside $G[S_C]$ and non-adjacent w.h.p. for which both literal
     Algorithm 1 (`pbsRunDefault`) and EVERY vertex-expanding bidirectional search
     (`BidirectionalExpansion G.neighborFinset`) exceed $C n^{(1 - 1/\log\log n)/2}$ neighbor
     inspections w.h.p. and in expectation for every $C > 0$.
   - `Papers.arxiv_2608_19538.theo_main_disproof_core_oracle_runtime` ($\beta \in (2, 5/2)$):
     the same super-$O(n^{(1 - 1/\log\log n)/2})$ lower bound holds even for bidirectional search
     with a core-only neighbor oracle (`coreNeighbors G (weightCore W)`).
   - `Papers.arxiv_2608_19538.theo_preproc_disproof_pruning_runtime` ($\beta \in [2, 3)$):
     on the same connected core pairs, literal Algorithm 1 exceeds $n^{C / \log\log n}$ neighbor
     inspections w.h.p. for every $C > 0$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2608_19538

section Section4AnalyticDisproofs

/-- **Disproof of line 826 (exponential inequality)**: for all $x > 0$, $1 - e^{-x} < x$,
contradicting the inequality $1 - e^{-x} \ge x$ applied in `main.tex`, line 826. -/
theorem one_sub_exp_neg_lt {x : ℝ} (hx : 0 < x) : 1 - Real.exp (-x) < x := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  linarith

/-- **Disproof of line 826 (probability bound $> 1$)**: for any average degree $d > 4/3$,
the lower bound $\frac{3d}{4}$ on a conditional probability claimed in `main.tex`, line 826
strictly exceeds $1$. -/
theorem three_fourths_mul_gt_one {d : ℝ} (hd : 4 / 3 < d) : 1 < (3 / 4 : ℝ) * d := by
  linarith

/-- **Disproof of lines 839–841 (pruning volume product)**: for nonnegative volumes with
$\mathrm{Vol}(A) \ge \frac{3}{4}(\mathrm{Vol}(A) + \mathrm{Vol}(B)) > 0$, the product
$\frac{\mathrm{Vol}(B)}{\mathrm{Vol}(A)+\mathrm{Vol}(B)}
(1 - \frac{\mathrm{Vol}(A)}{\mathrm{Vol}(A)+\mathrm{Vol}(B)})$ is AT MOST $\frac{1}{16}$
(opposite to the claimed $\ge \frac{1}{16}$ in `main.tex`, lines 839–841). -/
theorem pruning_volume_product_le_one_sixteenth {volA volB : ℝ}
    (hB : 0 ≤ volB) (hpos : 0 < volA + volB)
    (h34 : (3 / 4 : ℝ) * (volA + volB) ≤ volA) :
    (volB / (volA + volB)) * (1 - volA / (volA + volB)) ≤ 1 / 16 := by
  have h1 : 1 - volA / (volA + volB) = volB / (volA + volB) := by
    field_simp [hpos.ne']; ring
  have hratio : volB / (volA + volB) ≤ 1 / 4 := by
    rw [div_le_iff₀ hpos]; linarith
  have hnn : 0 ≤ volB / (volA + volB) := div_nonneg hB hpos.le
  rw [h1]
  nlinarith

/-- Strict form of `pruning_volume_product_le_one_sixteenth`: whenever
$\mathrm{Vol}(A) > \frac{3}{4}(\mathrm{Vol}(A) + \mathrm{Vol}(B))$, the product is strictly
less than $\frac{1}{16}$. -/
theorem pruning_volume_product_lt_one_sixteenth {volA volB : ℝ}
    (hB : 0 ≤ volB) (hpos : 0 < volA + volB)
    (h34 : (3 / 4 : ℝ) * (volA + volB) < volA) :
    (volB / (volA + volB)) * (1 - volA / (volA + volB)) < 1 / 16 := by
  have h1 : 1 - volA / (volA + volB) = volB / (volA + volB) := by
    field_simp [hpos.ne']; ring
  have hratio : volB / (volA + volB) < 1 / 4 := by
    rw [div_lt_iff₀ hpos]; linarith
  have hnn : 0 ≤ volB / (volA + volB) := div_nonneg hB hpos.le
  rw [h1]
  nlinarith

private theorem sum_range_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  cases N with
  | zero => norm_num
  | succ M =>
    have haux : ∀ m : ℕ,
        ∑ k ∈ Finset.range (m + 1), (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 - 1 / ((m + 1 : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have hstep : (((m + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
            1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
          have hsub : 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) =
              1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
            field_simp [hm1.ne', hm2.ne']
            push_cast; ring
          rw [hsub, one_div]
          refine inv_anti₀ (mul_pos hm1 hm2) ?_
          push_cast; nlinarith
        linarith
    have hpos : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
    linarith [haux M]

private theorem harmonic_dyadic_ge (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ m), (((k + 1 : ℕ) : ℝ))⁻¹ := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hsplit : Finset.range (2 ^ (m + 1)) =
        Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      omega
    have hdisj : Disjoint (Finset.range (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦
        (Finset.mem_range.mp hk1).not_ge (Finset.mem_Ico.mp hk2).1
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 / 2 : ℝ) ≤
        ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (((k + 1 : ℕ) : ℝ))⁻¹ := by
      have hterm : ∀ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
          (((2 ^ (m + 1) : ℕ) : ℝ))⁻¹ ≤ (((k + 1 : ℕ) : ℝ))⁻¹ := fun k hk ↦ by
        have hklt : k < 2 ^ (m + 1) := (Finset.mem_Ico.mp hk).2
        exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 2 ^ (m + 1)))
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
      have hcard : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ]; omega
      rw [hcard] at hsum
      have hval : ((2 ^ m : ℕ) : ℝ) * (((2 ^ (m + 1) : ℕ) : ℝ))⁻¹ = 1 / 2 := by
        push_cast
        rw [pow_succ]
        have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    linarith

private theorem summable_nat_succ_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-p)) := by
  have h := (Real.summable_nat_rpow_inv.mpr hp).comp_injective Nat.succ_injective
  refine h.congr fun k ↦ ?_
  simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg (k + 1))]

/-- **Disproof of line 744 (unbounded power-law expected degree)**: for every real bound $B$,
there exists a power-law exponent $\beta \in (2, 3)$ whose exact normalized power-law expected
degree $\sum_{k \ge 1} k \cdot k^{-\beta} / \sum_{k \ge 1} k^{-\beta}$ strictly exceeds $B$. -/
theorem powerLaw_expectedDegree_unbounded (B : ℝ) :
    ∃ β : ℝ, 2 < β ∧ β < 3 ∧
      B < (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (1 - β)) /
          (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-β)) := by
  let M_exp : ℕ := Nat.ceil (4 * max B 1) + 2
  let M : ℕ := 2 ^ M_exp
  have hharm : 2 * max B 1 + 1 ≤ ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ))⁻¹ := by
    have h1 := harmonic_dyadic_ge M_exp
    have h2 : 4 * max B 1 ≤ (M_exp : ℝ) := by
      have : (Nat.ceil (4 * max B 1) : ℝ) ≤ (M_exp : ℝ) := by
        exact_mod_cast Nat.le_add_right _ 2
      exact (Nat.le_ceil _).trans this
    linarith
  let f : ℝ → ℝ := fun β ↦ ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ (1 - β)
  have hf_cont : Continuous f := by
    have haux : ∀ S : Finset ℕ,
        Continuous (fun β : ℝ ↦ ∑ k ∈ S, ((k + 1 : ℕ) : ℝ) ^ (1 - β)) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s has ih =>
        have ha_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have ha_cont : Continuous (fun β : ℝ ↦ ((a + 1 : ℕ) : ℝ) ^ (1 - β)) :=
          Continuous.rpow continuous_const (continuous_const.sub continuous_id)
            (fun _ ↦ Or.inl ha_ne)
        exact (ha_cont.add ih).congr fun β ↦
          (Finset.sum_cons (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (1 - β)) has).symm
    exact haux (Finset.range M)
  have hf2 : f 2 = ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ))⁻¹ := by
    simp only [f]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    norm_num
    rw [Real.rpow_neg_one]
  have hf_gt : 2 * max B 1 < f 2 := by linarith
  have hev : ∀ᶠ β : ℝ in 𝓝 (2 : ℝ), 2 * max B 1 < f β :=
    hf_cont.continuousAt.eventually (Ioi_mem_nhds hf_gt)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hball⟩
  let β : ℝ := 2 + min (δ / 2) (1 / 2)
  have hβ2 : 2 < β := by
    have : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
    linarith
  have hβ3 : β < 3 := by
    have : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  have hdist : dist β 2 < δ := by
    rw [Real.dist_eq]
    have h1 : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
    have h2 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
    simp only [β, add_sub_cancel_left, abs_of_pos h1]
    linarith
  have hfβ : 2 * max B 1 < f β := hball hdist
  have hsum_num : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (1 - β)) := by
    have h := summable_nat_succ_rpow_neg (p := β - 1) (by linarith)
    refine h.congr fun k ↦ ?_
    congr 1; ring
  have hsum_den : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-β)) :=
    summable_nat_succ_rpow_neg (by linarith)
  have hnum_ge : f β ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (1 - β) :=
    hsum_num.sum_le_tsum (Finset.range M) (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hden_pos : 0 < ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-β) := by
    have h0 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) ^ (-β) := by norm_num
    exact h0.trans_le (hsum_den.le_tsum 0 fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hden_le2 : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ 2 := by
    refine le_of_tendsto hsum_den.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    calc ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-β)
        ≤ ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num; linarith)
      _ ≤ 2 := sum_range_inv_sq_le_two N
  refine ⟨β, hβ2, hβ3, ?_⟩
  rw [lt_div_iff₀ hden_pos]
  have hB_le : B ≤ max B 1 := le_max_left _ _
  have hmax_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  nlinarith

/-- **Explicit disproof of `main.tex`, line 744**: there exists $\beta \in (2, 3)$ whose exact
power-law expected degree strictly exceeds $\pi^2 / 6$. -/
theorem powerLaw_expectedDegree_exceeds_pi_sq_div_six :
    ∃ β : ℝ, 2 < β ∧ β < 3 ∧
      Real.pi ^ 2 / 6 <
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (1 - β)) /
          (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-β)) :=
  powerLaw_expectedDegree_unbounded (Real.pi ^ 2 / 6)

end Section4AnalyticDisproofs

section DisconnectedDisproofs

private theorem exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have hp := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      convert hp using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := (hasDerivAt_neg t).exp
      convert h using 1; ring
    have h4 := (h1.add h2).sub h3
    convert h4 using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hderiv t).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have hg0 : g 0 = 0 := by simp [g]
  have hle : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, hg0] at hle
  linarith

private theorem exp_neg_two_mul_le_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2) :
    Real.exp (-2 * p) ≤ 1 - p := by
  have h := exp_neg_le_one_sub_add_half_sq (x := 2 * p) (by linarith)
  have hring : -(2 * p) = -2 * p := by ring
  rw [hring] at h
  nlinarith

private theorem exists_adj_of_reachable_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (hreach : G.Reachable u v) (hne : u ≠ v) : ∃ b, G.Adj u b := by
  rcases hreach with ⟨p⟩
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ b _ hadj _ => exact ⟨b, hadj⟩

/-- Core disconnectedness lower bound on `canonicalPowerLawFamily`: for EVERY $\beta \in [2, 3)$,
every $n \ge 4$, $s = 0$ ($w_0 = 1$), and EVERY $t \neq s$, the probability that $s$ and $t$ are
disconnected in $G \sim \mathrm{ChungLu}(W_n)$ is at least $e^{-2}$ (exceeding $1/8$). -/
theorem chungLu_canonical_disconnected_prob_ge {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3)
    {n : ℕ} (hn4 : 4 ≤ n) (t : Fin n) (ht : t ≠ ⟨0, by omega⟩) :
    Real.exp (-2) ≤
      (chungLuMeasure ((canonicalPowerLawFamily hβ2 hβ3).weights n (by omega))).real
        {G : SimpleGraph (Fin n) | ¬ G.Reachable ⟨0, by omega⟩ t} := by
  let W := (canonicalPowerLawFamily hβ2 hβ3).weights n (by omega)
  let s : Fin n := ⟨0, by omega⟩
  have hsub : {G : SimpleGraph (Fin n) |
      ∀ u ∈ ({s} : Finset (Fin n)), ∀ v ∈ (Finset.univ.erase s), ¬ G.Adj u v} ⊆
      {G : SimpleGraph (Fin n) | ¬ G.Reachable s t} := by
    intro G hG hreach
    rcases exists_adj_of_reachable_ne hreach ht.symm with ⟨b, hadj⟩
    exact hG s (Finset.mem_singleton_self s) b
      (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ b⟩) hadj
  have hdisj : Disjoint ({s} : Finset (Fin n)) (Finset.univ.erase s) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase s _)
  have hno := chungLuMeasure_real_no_edges_between W {s} (Finset.univ.erase s) hdisj
  have hmono := measureReal_mono (μ := chungLuMeasure W) hsub (measure_ne_top _ _)
  have hW_ge_n : (n : ℝ) ≤ totalWeight W := by
    rw [← volume_univ, volume_eq_sum]
    calc (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ v : Fin n, W.weight v := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [canonicalPowerLawFamily_weight]
          exact one_le_canonicalWeightFn (by linarith) (by omega) v
  have hws : W.weight s = 1 := by
    rw [canonicalPowerLawFamily_weight]
    exact canonicalWeightFn_zero (by omega)
  have hp_le_half : ∀ v ∈ Finset.univ.erase s, edgeProb W s v ≤ 1 / 2 := fun v _ ↦ by
    rw [edgeProb_eq, hws, one_mul]
    have hwv : W.weight v ≤ Real.sqrt (n : ℝ) := by
      rw [canonicalPowerLawFamily_weight]
      exact canonicalWeightFn_le_sqrt β n v
    have hsqrt_le : 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    rw [div_le_iff₀ (totalWeight_pos W)]
    linarith
  have hprod_ge : ∏ v ∈ Finset.univ.erase s, Real.exp (-2 * edgeProb W s v) ≤
      ∏ v ∈ Finset.univ.erase s, (1 - edgeProb W s v) := by
    refine Finset.prod_le_prod₀ (fun v _ ↦ (Real.exp_pos _).le) fun v hv ↦ ?_
    exact exp_neg_two_mul_le_one_sub (edgeProb_nonneg W s v) (hp_le_half v hv)
  have hexp_sum : ∏ v ∈ Finset.univ.erase s, Real.exp (-2 * edgeProb W s v) =
      Real.exp (-2 * ∑ v ∈ Finset.univ.erase s, edgeProb W s v) := by
    rw [← Real.exp_sum, Finset.mul_sum]
  have hsum_le1 : ∑ v ∈ Finset.univ.erase s, edgeProb W s v ≤ 1 := by
    calc ∑ v ∈ Finset.univ.erase s, edgeProb W s v
        = ∑ v ∈ Finset.univ.erase s, W.weight v / totalWeight W := by
          refine Finset.sum_congr rfl fun v _ ↦ by rw [edgeProb_eq, hws, one_mul]
      _ = (∑ v ∈ Finset.univ.erase s, W.weight v) / totalWeight W := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ v : Fin n, W.weight v) / totalWeight W :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg fun v ↦ W.weight_nonneg v) (totalWeight_pos W).le
      _ = 1 := by
          rw [← volume_eq_sum, volume_univ, div_self (totalWeight_pos W).ne']
  have hno_simp : (chungLuMeasure W).real
      {G : SimpleGraph (Fin n) |
        ∀ u ∈ ({s} : Finset (Fin n)), ∀ v ∈ Finset.univ.erase s, ¬ G.Adj u v} =
      ∏ v ∈ Finset.univ.erase s, (1 - edgeProb W s v) := by
    simpa [Finset.prod_singleton] using hno
  calc Real.exp (-2)
      ≤ Real.exp (-2 * ∑ v ∈ Finset.univ.erase s, edgeProb W s v) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ∏ v ∈ Finset.univ.erase s, Real.exp (-2 * edgeProb W s v) := hexp_sum.symm
    _ ≤ ∏ v ∈ Finset.univ.erase s, (1 - edgeProb W s v) := hprod_ge
    _ = (chungLuMeasure W).real
          {G : SimpleGraph (Fin n) |
            ∀ u ∈ ({s} : Finset (Fin n)), ∀ v ∈ Finset.univ.erase s, ¬ G.Adj u v} :=
        hno_simp.symm
    _ ≤ (chungLuMeasure W).real {G : SimpleGraph (Fin n) | ¬ G.Reachable s t} := hmono

/-- **Case-2 Refutation of Theorem 1.2 (`\label{theo:preproc}`, `main.tex`, lines 502–504) —
No-Path Failure**: for every $\beta \in [2, 3)$, on `canonicalPowerLawFamily`, for $s = 0$ and
any $t \neq s$, for all $n \ge 4$, the probability that an $s$–$t$ path exists (hence that
`pbsRunDefault` returns one) is at most $1 - e^{-2}$. -/
theorem theo_preproc_disproof_disconnected {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3) :
    ∀ n : ℕ, ∀ (hn4 : 4 ≤ n) (t : Fin n), t ≠ ⟨0, by omega⟩ →
      (chungLuMeasure ((canonicalPowerLawFamily hβ2 hβ3).weights n (by omega))).real
        {G : SimpleGraph (Fin n) | (pbsRunDefaultClassical G ⟨0, by omega⟩ t).walk.isSome} ≤
        1 - Real.exp (-2) := by
  intro n hn4 t ht
  let W := (canonicalPowerLawFamily hβ2 hβ3).weights n (by omega)
  let s : Fin n := ⟨0, by omega⟩
  have hge := chungLu_canonical_disconnected_prob_ge hβ2 hβ3 hn4 t ht
  have heq : {G : SimpleGraph (Fin n) | (pbsRunDefaultClassical G s t).walk.isSome} =
      {G : SimpleGraph (Fin n) | ¬ G.Reachable s t}ᶜ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
    exact pbsRunDefaultClassical_isSome_iff_reachable G s t
  rw [heq, probReal_compl_eq_one_sub (μ := chungLuMeasure W) (Set.toFinite _).measurableSet]
  linarith

/-- **Case-2 Refutation of Theorem 1.1 (`\label{theo:main}`, `main.tex`, lines 497–499) —
No-Path Failure**: for every $\beta \in (2, 3)$, on `canonicalPowerLawFamily` (inhabiting all
Section 2 standing hypotheses), for $s = 0$ and any $t \neq s$, for all $n \ge 4$, the
probability that `pbsRunDefaultClassical G s t` (or ANY sound algorithm) returns an $s$–$t$ path
is at most $1 - e^{-2}$, contradicting the claim that an $s$–$t$ path is returned with high
probability. -/
theorem theo_main_disproof_disconnected {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3) :
    ∀ n : ℕ, ∀ (hn4 : 4 ≤ n) (t : Fin n), t ≠ ⟨0, by omega⟩ →
      (chungLuMeasure ((canonicalPowerLawFamily hβ2.le hβ3).weights n (by omega))).real
        {G : SimpleGraph (Fin n) | (pbsRunDefaultClassical G ⟨0, by omega⟩ t).walk.isSome} ≤
        1 - Real.exp (-2) :=
  theo_preproc_disproof_disconnected hβ2.le hβ3

end DisconnectedDisproofs

section ConnectedCoreRuntimeDisproofs

/-- Explicit rank cutoff $\lfloor n (\sqrt{n} / \log n)^{1 - \beta} \rfloor$ used to pick two
connected, non-adjacent core vertices with weights in $[\frac{\sqrt{n}}{2 \log n},
\frac{\sqrt{n}}{\log n}]$. -/
noncomputable def midCoreRank (β : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) ^ (1 - β)⌋₊

/-- Explicit core source vertex $s_n \in \mathrm{Fin}\, n$ with weight $\Theta(\sqrt{n}/\log n)$. -/
noncomputable def midCoreSource (β : ℝ) (n : ℕ) (hn : 1 ≤ n) : Fin n :=
  if h : midCoreRank β n + 1 < n then ⟨n - (midCoreRank β n + 1), by omega⟩ else ⟨0, hn⟩

/-- Explicit core target vertex $t_n \in \mathrm{Fin}\, n$ with weight $\Theta(\sqrt{n}/\log n)$. -/
noncomputable def midCoreTarget (β : ℝ) (n : ℕ) (hn : 1 ≤ n) : Fin n :=
  if h : midCoreRank β n + 2 < n then ⟨n - (midCoreRank β n + 2), by omega⟩ else ⟨0, hn⟩

private theorem tendsto_sqrt_div_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have hbase := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero
  simp only [one_mul, add_zero] at hbase
  have hpos : ∀ᶠ y : ℝ in atTop, 0 < (Real.log y) ^ 2 / y := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    exact div_pos (sq_pos_of_pos (Real.log_pos hy)) (zero_lt_one.trans hy)
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbase hpos)
  have hsqrt : Tendsto (fun y : ℝ ↦ Real.sqrt (y / (Real.log y) ^ 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hinv.congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y _
      simp [inv_div]))
  refine (hsqrt.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hlog : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_nat hn3)
  simp only [Function.comp_apply, Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_sq hlog.le]

private theorem eventually_midCore_properties {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 1 ≤ n),
      let W := (canonicalPowerLawFamily hβ2 hβ3).weights n hn
      let s := midCoreSource β n hn
      let t := midCoreTarget β n hn
      s ≠ t ∧
      Real.sqrt (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ W.weight s ∧
      W.weight s < Real.sqrt (n : ℝ) / Real.log (n : ℝ) ∧
      Real.sqrt (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ W.weight t ∧
      W.weight t < Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
  have h3β : 0 < 3 - β := sub_pos.mpr hβ3
  have hβ1 : 0 < β - 1 := by linarith
  have hpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 - β) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (3 - β) / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,
    tendsto_sqrt_div_log_atTop.eventually_ge_atTop 4,
    hpow_top.eventually_ge_atTop 4] with n hn4 hx4 hpow4 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_nat (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  let x : ℝ := Real.sqrt (n : ℝ) / Real.log (n : ℝ)
  have hx_ge4 : 4 ≤ x := hx4
  have hx_pos : 0 < x := by linarith
  have hx_le_sqrt : x ≤ Real.sqrt (n : ℝ) := div_le_self (Real.sqrt_nonneg _) hlog1.le
  have hnx_ge4 : 4 ≤ (n : ℝ) * x ^ (1 - β) := by
    have h1 : (Real.sqrt (n : ℝ)) ^ (1 - β) ≤ x ^ (1 - β) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hx_le_sqrt (by linarith)
    have h2 : (n : ℝ) * (Real.sqrt (n : ℝ)) ^ (1 - β) = (n : ℝ) ^ ((3 - β) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_one_add' hn_pos.le (by linarith : (1 : ℝ) + 1 / 2 * (1 - β) ≠ 0)]
      congr 1; ring
    nlinarith
  have hnx_le_half : (n : ℝ) * x ^ (1 - β) ≤ (n : ℝ) / 4 := by
    have h1 : x ^ (1 - β) ≤ (4 : ℝ) ^ (-1 : ℝ) := by
      calc x ^ (1 - β) ≤ (4 : ℝ) ^ (1 - β) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hx_ge4 (by linarith)
        _ ≤ (4 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h1
    nlinarith
  let k : ℕ := midCoreRank β n
  have hk_ge4 : 4 ≤ k := Nat.le_floor hnx_ge4
  have hk_le : (k : ℝ) ≤ (n : ℝ) * x ^ (1 - β) := Nat.floor_le (by positivity)
  have hk_lt_n : k + 2 < n := by
    have hk_nat : (k : ℝ) ≤ (n : ℝ) / 4 := hk_le.trans hnx_le_half
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hlt_r : ((k + 2 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast hlt_r
  have hk1_lt_n : k + 1 < n := by omega
  let W := (canonicalPowerLawFamily hβ2 hβ3).weights n hn1
  let s := midCoreSource β n hn1
  let t := midCoreTarget β n hn1
  have hs_val : s = ⟨n - (k + 1), by omega⟩ := by
    simp only [s, midCoreSource, show midCoreRank β n + 1 < n from hk1_lt_n, ↓reduceDIte]
    rfl
  have ht_val : t = ⟨n - (k + 2), by omega⟩ := by
    simp only [t, midCoreTarget, show midCoreRank β n + 2 < n from hk_lt_n, ↓reduceDIte]
    rfl
  have hne : s ≠ t := by
    intro h
    have hval := congrArg Fin.val h
    rw [hs_val, ht_val] at hval
    simp only at hval
    omega
  -- Monotonicity + exact tail count gives tight upper and lower weight bounds for `s` and `t`.
  have htail_upper_idx : ∀ {y : ℝ}, 1 ≤ y → y ≤ Real.sqrt (n : ℝ) →
      ∀ i : Fin n, ⌊(n : ℝ) * y ^ (1 - β)⌋₊ < n - i.1 → W.weight i < y := by
    intro y hy1 hy_hi i hgt
    by_contra hge
    push Not at hge
    have hsub : Finset.Ici i ⊆ weightTailFinset W y := fun j hj ↦ by
      rw [mem_weightTailFinset]
      exact hge.trans ((canonicalPowerLawFamily hβ2 hβ3).nondecreasing n hn1 i j
        (Finset.mem_Ici.mp hj))
    have hcard_Ici : (Finset.Ici i).card = n - i.1 := by
      have hbij : (Finset.Ici i).card = (Finset.Ico i.1 n).card := by
        refine Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨Fin.le_def.mp (Finset.mem_Ici.mp hj), j.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_Ici.mpr (Fin.le_def.mpr (Finset.mem_Ico.mp hm).1), rfl⟩)
      rw [hbij, Nat.card_Ico]
    have htail_eq : (weightTailFinset W y).card = ⌊(n : ℝ) * y ^ (1 - β)⌋₊ := by
      have hW_eq : weightTailFinset W y =
          weightTailFinset (canonicalPowerLawWeights (show 1 < β by linarith) n hn1) y := by
        ext v
        simp only [mem_weightTailFinset, W, canonicalPowerLawFamily_weight,
          canonicalPowerLawWeights_weight]
      rw [hW_eq]
      exact canonicalPowerLawWeights_tail_card (show 1 < β by linarith) hn1 hy1 hy_hi
    have hle := Finset.card_le_card hsub
    rw [hcard_Ici, htail_eq] at hle
    omega
  have htail_lower_idx : ∀ {y : ℝ}, 1 ≤ y → y ≤ Real.sqrt (n : ℝ) →
      ∀ i : Fin n, n - i.1 ≤ ⌊(n : ℝ) * y ^ (1 - β)⌋₊ → y ≤ W.weight i := by
    intro y hy1 hy_hi i hle_fl
    by_contra hlt
    push Not at hlt
    have hsub : weightTailFinset W y ⊆ Finset.Ioi i := fun j hj ↦ by
      rw [Finset.mem_Ioi]
      by_contra hji
      push Not at hji
      have hwj : W.weight j ≤ W.weight i :=
        (canonicalPowerLawFamily hβ2 hβ3).nondecreasing n hn1 j i hji
      have hjy : y ≤ W.weight j := (mem_weightTailFinset W y j).mp hj
      linarith
    have hcard_Ioi : (Finset.Ioi i).card = n - 1 - i.1 := by
      have hbij : (Finset.Ioi i).card = (Finset.Ico (i.1 + 1) n).card := by
        refine Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp hj), j.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_Ioi.mpr (Fin.lt_def.mpr (Finset.mem_Ico.mp hm).1), rfl⟩)
      rw [hbij, Nat.card_Ico]
      omega
    have htail_eq : (weightTailFinset W y).card = ⌊(n : ℝ) * y ^ (1 - β)⌋₊ := by
      have hW_eq : weightTailFinset W y =
          weightTailFinset (canonicalPowerLawWeights (show 1 < β by linarith) n hn1) y := by
        ext v
        simp only [mem_weightTailFinset, W, canonicalPowerLawFamily_weight,
          canonicalPowerLawWeights_weight]
      rw [hW_eq]
      exact canonicalPowerLawWeights_tail_card (show 1 < β by linarith) hn1 hy1 hy_hi
    have hle := Finset.card_le_card hsub
    rw [hcard_Ioi, htail_eq] at hle
    have hi_lt : i.1 < n := i.2
    omega
  have hts_le : t ≤ s := by
    rw [Fin.le_def, ht_val, hs_val]; simp only; omega
  have hws_lt : W.weight s < x := by
    refine htail_upper_idx (by linarith) hx_le_sqrt s ?_
    rw [hs_val]; simp only; change k < n - (n - (k + 1)); omega
  have hwt_lt : W.weight t < x :=
    ((canonicalPowerLawFamily hβ2 hβ3).nondecreasing n hn1 t s hts_le).trans_lt hws_lt
  have hwt_ge : x / 2 ≤ W.weight t := by
    refine htail_lower_idx (by linarith) (by linarith) t ?_
    rw [ht_val]; simp only
    have hsub_t : n - (n - (k + 2)) = k + 2 := by omega
    rw [hsub_t]
    refine Nat.le_floor ?_
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (β - 1) := by
      conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hdiv_pow : (x / 2) ^ (1 - β) = (2 : ℝ) ^ (β - 1) * x ^ (1 - β) := by
      rw [Real.div_rpow hx_pos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        show -(1 - β) = β - 1 by ring, mul_comm]
    rw [hdiv_pow]
    have hmul : 2 * ((n : ℝ) * x ^ (1 - β)) ≤ (n : ℝ) * ((2 : ℝ) ^ (β - 1) * x ^ (1 - β)) := by
      have hnn : 0 ≤ (n : ℝ) * x ^ (1 - β) := by positivity
      nlinarith
    have hk2 : ((k + 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have : k + 2 ≤ 2 * k := by omega
      exact_mod_cast this
    linarith
  have hws_ge : x / 2 ≤ W.weight s :=
    hwt_ge.trans ((canonicalPowerLawFamily hβ2 hβ3).nondecreasing n hn1 t s hts_le)
  have hx2 : Real.sqrt (n : ℝ) / (2 * Real.log (n : ℝ)) = x / 2 := by
    simp only [x]; ring
  rw [hx2]
  exact ⟨hne, hws_ge, hws_lt, hwt_ge, hwt_lt⟩

/-- Shared good event on the connected mid-core pair `(midCoreSource, midCoreTarget)`: both
vertices lie in `weightCore` and `degreeCoreClassical`, $G[S_C]$ is connected, $s_n$ and $t_n$
are non-adjacent, and both have realized degree exceeding $\frac{\sqrt{n}}{8 \log n}$. -/
private noncomputable def midCoreBaseEvent {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3) (n : ℕ) :
    Set (SimpleGraph (Fin (n + 1))) :=
  let m := n + 1
  let W := (canonicalPowerLawFamily hβ2 hβ3).weights m (Nat.succ_pos n)
  let s := midCoreSource β m (Nat.succ_pos n)
  let t := midCoreTarget β m (Nat.succ_pos n)
  {G : SimpleGraph (Fin m) |
    s ∈ weightCore W ∧ t ∈ weightCore W ∧
    (s ∈ degreeCoreClassical G ∧ t ∈ degreeCoreClassical G) ∧
    (G.induce (weightCore W : Set (Fin m))).Connected ∧
    ¬ G.Adj s t ∧
    Real.sqrt (m : ℝ) / (8 * Real.log (m : ℝ)) <
      (min (vertexDegree G s) (vertexDegree G t) : ℝ)}

/-- Master connected-core degree lower bound on `canonicalPowerLawFamily` for ALL
$\beta \in [2, 3)$: on the explicit core pair `(midCoreSource, midCoreTarget)`, with high
probability `midCoreBaseEvent` holds. -/
private theorem connected_core_mid_degree_whp {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3) :
    Tendsto (fun n : ℕ ↦
      let m := n + 1
      let W := (canonicalPowerLawFamily hβ2 hβ3).weights m (Nat.succ_pos n)
      (chungLuMeasure W).real (midCoreBaseEvent hβ2 hβ3 n))
      atTop (𝓝 1) := by
  classical
  rcases lem_core_connected_and_diam hβ2 hβ3 (canonicalPowerLawFamily hβ2 hβ3) with
    ⟨Cdiam, _, hdiam⟩
  have hconn_fail : Tendsto (fun n : ℕ ↦
      let m := n + 1
      let W := (canonicalPowerLawFamily hβ2 hβ3).weights m (Nat.succ_pos n)
      (chungLuMeasure W).real
        {G : SimpleGraph (Fin m) |
          ¬ (G.induce (weightCore W : Set (Fin m))).Connected}) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        1 - (chungLuMeasure ((canonicalPowerLawFamily hβ2 hβ3).weights (n + 1)
          (Nat.succ_pos n))).real
          {G : SimpleGraph (Fin (n + 1)) |
            (G.induce (weightCore ((canonicalPowerLawFamily hβ2 hβ3).weights (n + 1)
              (Nat.succ_pos n)) : Set (Fin (n + 1)))).Connected ∧
            ((G.induce (weightCore ((canonicalPowerLawFamily hβ2 hβ3).weights (n + 1)
              (Nat.succ_pos n)) : Set (Fin (n + 1)))).diam : ℝ) ≤
              Cdiam * Real.log (Real.log ((n + 1 : ℕ) : ℝ))}) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiam
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h1
    let m := n + 1
    let W := (canonicalPowerLawFamily hβ2 hβ3).weights m (Nat.succ_pos n)
    have hsub : {G : SimpleGraph (Fin m) |
        ¬ (G.induce (weightCore W : Set (Fin m))).Connected} ⊆
        {G : SimpleGraph (Fin m) |
          (G.induce (weightCore W : Set (Fin m))).Connected ∧
          ((G.induce (weightCore W : Set (Fin m))).diam : ℝ) ≤
            Cdiam * Real.log (Real.log (m : ℝ))}ᶜ := fun G hG h ↦ hG h.1
    calc (chungLuMeasure W).real
          {G : SimpleGraph (Fin m) | ¬ (G.induce (weightCore W : Set (Fin m))).Connected}
        ≤ (chungLuMeasure W).real
            {G : SimpleGraph (Fin m) |
              (G.induce (weightCore W : Set (Fin m))).Connected ∧
              ((G.induce (weightCore W : Set (Fin m))).diam : ℝ) ≤
                Cdiam * Real.log (Real.log (m : ℝ))}ᶜ :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ = 1 - (chungLuMeasure W).real _ :=
          probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
  have hinv_log_sq : Tendsto (fun n : ℕ ↦ 1 / (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hlog2 : Tendsto (fun n : ℕ ↦ (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    exact tendsto_const_nhds.div_atTop hlog2
  have hexp_deg : Tendsto (fun n : ℕ ↦
      Real.exp (-(Real.sqrt ((n + 1 : ℕ) : ℝ) / (32 * Real.log ((n + 1 : ℕ) : ℝ)))))
      atTop (𝓝 0) := by
    have hinner : Tendsto (fun n : ℕ ↦
        Real.sqrt ((n + 1 : ℕ) : ℝ) / (32 * Real.log ((n + 1 : ℕ) : ℝ))) atTop atTop := by
      have h := (tendsto_sqrt_div_log_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
        (show (0 : ℝ) < 1 / 32 by norm_num)
      exact h.congr fun n ↦ by simp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hinner
  let err : ℕ → ℝ := fun n ↦
    (chungLuMeasure ((canonicalPowerLawFamily hβ2 hβ3).weights (n + 1) (Nat.succ_pos n))).real
      {G : SimpleGraph (Fin (n + 1)) |
        ¬ (G.induce (weightCore ((canonicalPowerLawFamily hβ2 hβ3).weights (n + 1)
          (Nat.succ_pos n)) : Set (Fin (n + 1)))).Connected} +
    1 / (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 +
    2 * Real.exp (-(Real.sqrt ((n + 1 : ℕ) : ℝ) / (32 * Real.log ((n + 1 : ℕ) : ℝ))))
  have herr : Tendsto err atTop (𝓝 0) := by
    have h := (hconn_fail.add hinv_log_sq).add (hexp_deg.const_mul 2)
    simpa [err] using h
  refine tendsto_prob_one_of_compl_le (Eventually.of_forall fun _ ↦ probReal_le_one _) ?_ herr
  have hmid := (tendsto_add_atTop_nat 1).eventually (eventually_midCore_properties hβ2 hβ3)
  have ht_small : ∀ᶠ n : ℕ in atTop,
      coreThreshold (n + 1) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) / (8 * Real.log ((n + 1 : ℕ) : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ((n : ℝ) ^ ((1 / 2 : ℝ) * coreGamma n) / Real.log (n : ℝ)) *
          (n : ℝ) ^ ((1 / 2 : ℝ) - (3 / 2 : ℝ) * coreGamma n)) atTop atTop := by
      have hA := tendsto_rpow_coreGamma_div_log_pow (α := 1 / 2) (by norm_num) 1
      have hB : Tendsto (fun n : ℕ ↦
          (n : ℝ) ^ ((1 / 2 : ℝ) - (3 / 2 : ℝ) * coreGamma n)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
        filter_upwards [eventually_ge_atTop 3,
          (tendsto_coreGamma_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)))]
          with n hn3 hg
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      simpa using hA.atTop_mul_atTop₀ hB
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_ge_atTop 3),
      (tendsto_add_atTop_nat 1).eventually (h1.eventually_ge_atTop 8)] with n hm3 hge
    let m := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_nat hm3)
    have hprod : ((m : ℝ) ^ ((1 / 2 : ℝ) * coreGamma m) / Real.log (m : ℝ)) *
        (m : ℝ) ^ ((1 / 2 : ℝ) - (3 / 2 : ℝ) * coreGamma m) =
        Real.sqrt (m : ℝ) / (coreThreshold m * Real.log (m : ℝ)) := by
      rw [Real.sqrt_eq_rpow, coreThreshold_eq, div_mul_eq_mul_div, ← Real.rpow_add hm_pos]
      have hmul : (m : ℝ) ^ ((1 / 2 : ℝ) * coreGamma m +
          ((1 / 2 : ℝ) - (3 / 2 : ℝ) * coreGamma m)) * (m : ℝ) ^ coreGamma m =
          (m : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      have ht_ne : (m : ℝ) ^ coreGamma m ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      rw [div_eq_div_iff hlog_pos.ne' (mul_ne_zero ht_ne hlog_pos.ne')]
      calc (m : ℝ) ^ ((1 / 2 : ℝ) * coreGamma m + ((1 / 2 : ℝ) - (3 / 2 : ℝ) * coreGamma m)) *
            ((m : ℝ) ^ coreGamma m * Real.log (m : ℝ))
          = ((m : ℝ) ^ ((1 / 2 : ℝ) * coreGamma m + ((1 / 2 : ℝ) - (3 / 2 : ℝ) * coreGamma m)) *
              (m : ℝ) ^ coreGamma m) * Real.log (m : ℝ) := by ring
        _ = (m : ℝ) ^ (1 / 2 : ℝ) * Real.log (m : ℝ) := by rw [hmul]
    have hge' : 8 ≤ Real.sqrt (m : ℝ) / (coreThreshold m * Real.log (m : ℝ)) := by
      have hge'' : 8 ≤ ((m : ℝ) ^ ((1 / 2 : ℝ) * coreGamma m) / Real.log (m : ℝ)) *
          (m : ℝ) ^ ((1 / 2 : ℝ) - (3 / 2 : ℝ) * coreGamma m) := hge
      rwa [hprod] at hge''
    have ht_pos : 0 < coreThreshold m := zero_lt_one.trans_le (one_le_coreThreshold hm3)
    have hmul := (le_div_iff₀ (mul_pos ht_pos hlog_pos)).mp hge'
    rw [le_div_iff₀ (by positivity)]
    linarith
  filter_upwards [eventually_ge_atTop 4, hmid, ht_small] with n hn4 hmid_n ht_sm
  let m := n + 1
  have hm4 : 4 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_nat (by omega))
  let W := (canonicalPowerLawFamily hβ2 hβ3).weights m (Nat.succ_pos n)
  let s := midCoreSource β m (Nat.succ_pos n)
  let t := midCoreTarget β m (Nat.succ_pos n)
  rcases hmid_n (Nat.succ_pos n) with ⟨hst, hws_lo, hws_hi, hwt_lo, hwt_hi⟩
  have hW_ge_m : (m : ℝ) ≤ totalWeight W := by
    rw [← volume_univ, volume_eq_sum]
    calc (m : ℝ) = ∑ _v : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ v : Fin m, W.weight v := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [canonicalPowerLawFamily_weight]
          exact one_le_canonicalWeightFn (by linarith) (Nat.succ_pos n) v
  have hs_core : s ∈ weightCore W := by
    rw [mem_weightCore, Fintype.card_fin]
    have h1 : Real.sqrt (m : ℝ) / (8 * Real.log (m : ℝ)) ≤
        Real.sqrt (m : ℝ) / (2 * Real.log (m : ℝ)) := by
      have hsq : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have h8 : 2 * Real.log (m : ℝ) ≤ 8 * Real.log (m : ℝ) := by linarith
      exact div_le_div_of_nonneg_left hsq (by positivity) h8
    exact (ht_sm.trans h1).trans hws_lo
  have ht_core : t ∈ weightCore W := by
    rw [mem_weightCore, Fintype.card_fin]
    have h1 : Real.sqrt (m : ℝ) / (8 * Real.log (m : ℝ)) ≤
        Real.sqrt (m : ℝ) / (2 * Real.log (m : ℝ)) := by
      have hsq : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have h8 : 2 * Real.log (m : ℝ) ≤ 8 * Real.log (m : ℝ) := by linarith
      exact div_le_div_of_nonneg_left hsq (by positivity) h8
    exact (ht_sm.trans h1).trans hwt_lo
  -- Expected degree lower bound for any vertex with weight ≥ √m / (2 log m).
  have hdeg_prob : ∀ u : Fin m, Real.sqrt (m : ℝ) / (2 * Real.log (m : ℝ)) ≤ W.weight u →
      (chungLuMeasure W).real
        {G : SimpleGraph (Fin m) |
          (vertexDegree G u : ℝ) ≤ Real.sqrt (m : ℝ) / (8 * Real.log (m : ℝ))} ≤
        Real.exp (-(Real.sqrt (m : ℝ) / (32 * Real.log (m : ℝ)))) := fun u hwu ↦ by
    let μ : ℝ := ∑ v ∈ Finset.univ.erase u, edgeProb W u v
    have hμ_eq : μ = W.weight u * (totalWeight W - W.weight u) / totalWeight W := by
      simp only [μ, edgeProb_eq, ← Finset.sum_div, ← Finset.mul_sum]
      congr 1; congr 1
      have htot : totalWeight W = ∑ v : Fin m, W.weight v :=
        (volume_univ W).symm.trans (volume_eq_sum W _)
      rw [htot, Finset.sum_erase_eq_sub (Finset.mem_univ u)]
    have hwu_le_halfW : W.weight u ≤ totalWeight W / 2 := by
      have hw_sq : W.weight u ≤ Real.sqrt (m : ℝ) := by
        rw [canonicalPowerLawFamily_weight]
        exact canonicalWeightFn_le_sqrt β m u
      have hsqrt_le : 2 * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
        have hsq : (2 * Real.sqrt (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
        nlinarith [Real.sqrt_nonneg (m : ℝ)]
      linarith
    have hμ_ge : Real.sqrt (m : ℝ) / (4 * Real.log (m : ℝ)) ≤ μ := by
      rw [hμ_eq]
      have h1 : totalWeight W / 2 ≤ totalWeight W - W.weight u := by linarith
      have h2 : W.weight u / 2 ≤ W.weight u * (totalWeight W - W.weight u) / totalWeight W := by
        rw [div_le_div_iff₀ (by norm_num) (totalWeight_pos W)]
        nlinarith [W.weight_nonneg u]
      have h3 : Real.sqrt (m : ℝ) / (4 * Real.log (m : ℝ)) =
          (Real.sqrt (m : ℝ) / (2 * Real.log (m : ℝ))) / 2 := by ring
      linarith
    have hsub : {G : SimpleGraph (Fin m) |
        (vertexDegree G u : ℝ) ≤ Real.sqrt (m : ℝ) / (8 * Real.log (m : ℝ))} ⊆
        {G : SimpleGraph (Fin m) | (vertexDegree G u : ℝ) ≤ μ / 2} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      have hhalf : Real.sqrt (m : ℝ) / (8 * Real.log (m : ℝ)) =
          (Real.sqrt (m : ℝ) / (4 * Real.log (m : ℝ))) / 2 := by ring
      linarith
    have hch := chungLu_degree_lower_chernoff W u
    calc (chungLuMeasure W).real
          {G : SimpleGraph (Fin m) |
            (vertexDegree G u : ℝ) ≤ Real.sqrt (m : ℝ) / (8 * Real.log (m : ℝ))}
        ≤ (chungLuMeasure W).real
            {G : SimpleGraph (Fin m) | (vertexDegree G u : ℝ) ≤ μ / 2} :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ Real.exp (-μ / 8) := hch
      _ ≤ Real.exp (-(Real.sqrt (m : ℝ) / (32 * Real.log (m : ℝ)))) := by
          refine Real.exp_le_exp.mpr ?_
          have h8 : Real.sqrt (m : ℝ) / (32 * Real.log (m : ℝ)) =
              (Real.sqrt (m : ℝ) / (4 * Real.log (m : ℝ))) / 8 := by ring
          linarith
  have hadj_prob : (chungLuMeasure W).real {G : SimpleGraph (Fin m) | G.Adj s t} ≤
      1 / (Real.log (m : ℝ)) ^ 2 := by
    rw [chungLuMeasure_real_adj W hst, edgeProb_eq]
    have hprod : W.weight s * W.weight t ≤ (m : ℝ) / (Real.log (m : ℝ)) ^ 2 := by
      have h1 : W.weight s * W.weight t ≤
          (Real.sqrt (m : ℝ) / Real.log (m : ℝ)) * (Real.sqrt (m : ℝ) / Real.log (m : ℝ)) :=
        mul_le_mul hws_hi.le hwt_hi.le (W.weight_nonneg t) (by positivity)
      have h2 : (Real.sqrt (m : ℝ) / Real.log (m : ℝ)) * (Real.sqrt (m : ℝ) / Real.log (m : ℝ)) =
          (m : ℝ) / (Real.log (m : ℝ)) ^ 2 := by
        rw [div_mul_div_comm, ← sq, Real.sq_sqrt hm_pos.le, sq]
      linarith
    rw [div_le_iff₀ (totalWeight_pos W)]
    calc W.weight s * W.weight t ≤ (m : ℝ) / (Real.log (m : ℝ)) ^ 2 := hprod
      _ = 1 / (Real.log (m : ℝ)) ^ 2 * (m : ℝ) := by ring
      _ ≤ 1 / (Real.log (m : ℝ)) ^ 2 * totalWeight W :=
          mul_le_mul_of_nonneg_left hW_ge_m (by positivity)
  let goodEv : Set (SimpleGraph (Fin m)) := midCoreBaseEvent hβ2 hβ3 n
  let bad1 : Set (SimpleGraph (Fin m)) :=
    {G | ¬ (G.induce (weightCore W : Set (Fin m))).Connected}
  let bad2 : Set (SimpleGraph (Fin m)) := {G | G.Adj s t}
  let bad3 : Set (SimpleGraph (Fin m)) :=
    {G | (vertexDegree G s : ℝ) ≤ Real.sqrt (m : ℝ) / (8 * Real.log (m : ℝ))}
  let bad4 : Set (SimpleGraph (Fin m)) :=
    {G | (vertexDegree G t : ℝ) ≤ Real.sqrt (m : ℝ) / (8 * Real.log (m : ℝ))}
  have hcompl_sub : goodEvᶜ ⊆ bad1 ∪ bad2 ∪ bad3 ∪ bad4 := by
    intro G hG
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    simp only [bad1, bad2, bad3, bad4, Set.mem_ofPred_eq, not_not, not_le] at h1 h2 h3 h4
    apply hG
    refine ⟨hs_core, ht_core, ?_, h1, h2, ?_⟩
    · constructor
      · rw [mem_degreeCoreClassical, Fintype.card_fin]
        exact ht_sm.trans h3.le
      · rw [mem_degreeCoreClassical, Fintype.card_fin]
        exact ht_sm.trans h4.le
    · exact lt_min h3 h4
  have hbad_le : (chungLuMeasure W).real (bad1 ∪ bad2 ∪ bad3 ∪ bad4) ≤ err n := by
    have hu1 := measureReal_union_le (μ := chungLuMeasure W) (bad1 ∪ bad2 ∪ bad3) bad4
    have hu2 := measureReal_union_le (μ := chungLuMeasure W) (bad1 ∪ bad2) bad3
    have hu3 := measureReal_union_le (μ := chungLuMeasure W) bad1 bad2
    have h3 := hdeg_prob s hws_lo
    have h4 := hdeg_prob t hwt_lo
    simp only [err]
    linarith
  have hge := probReal_compl_ge (μ := chungLuMeasure W)
    (Set.toFinite goodEv).measurableSet hcompl_sub
  exact (sub_le_sub_left hbad_le 1).trans hge

/-- **Case-2 Refutation of Theorem 1.1 (`\label{theo:main}`, `main.tex`, lines 497–499) —
Connected-Core Runtime Lower Bound**: for every $\beta \in (2, 3)$ and EVERY constant $C$,
on `canonicalPowerLawFamily` (inhabiting all Section 2 standing hypotheses), the explicit core
vertices $s_n = \mathrm{midCoreSource}\,\beta\,n$ and $t_n = \mathrm{midCoreTarget}\,\beta\,n$
satisfy with probability tending to $1$:
1. $s_n, t_n \in S_C$ (both weight core and realized degree core) and $G[S_C]$ is connected
   (so $s_n$ and $t_n$ ARE connected inside the core);
2. $\neg G.\mathrm{Adj}\, s_n\, t_n$ (so $\mathrm{dist}(s_n, t_n) \ge 2$);
3. literal Algorithm 1 (`pbsRunDefaultClassical G s_n t_n`) inspects strictly more than
   $C n^{(1 - 1/\log\log n)/2}$ neighbors; and
4. EVERY vertex-expanding bidirectional search
   `E : BidirectionalExpansion (neighborFinsetClassical G) s_n t_n`
   (even skipping the pruning phase on $S_C$ and expanding the smaller frontier first) inspects
   strictly more than $C n^{(1 - 1/\log\log n)/2}$ neighbors. -/
theorem theo_main_disproof_runtime_connected {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3)
    (C : ℝ) :
    Tendsto (fun n : ℕ ↦
      let m := n + 1
      let W := (canonicalPowerLawFamily hβ2.le hβ3).weights m (Nat.succ_pos n)
      let s := midCoreSource β m (Nat.succ_pos n)
      let t := midCoreTarget β m (Nat.succ_pos n)
      (chungLuMeasure W).real
        {G : SimpleGraph (Fin m) |
          s ∈ weightCore W ∧ t ∈ weightCore W ∧
          (s ∈ degreeCoreClassical G ∧ t ∈ degreeCoreClassical G) ∧
          (G.induce (weightCore W : Set (Fin m))).Connected ∧
          ¬ G.Adj s t ∧
          C * (m : ℝ) ^ ((1 - coreGamma m) / 2) < ((pbsRunDefaultClassical G s t).edgeScans : ℝ) ∧
          ∀ E : BidirectionalExpansion (neighborFinsetClassical G) s t,
            C * (m : ℝ) ^ ((1 - coreGamma m) / 2) <
              (biExpandCost (neighborFinsetClassical G) E.steps : ℝ)})
      atTop (𝓝 1) := by
  have hbase := connected_core_mid_degree_whp hβ2.le hβ3
  have hdom : ∀ᶠ n : ℕ in atTop,
      C * ((n + 1 : ℕ) : ℝ) ^ ((1 - coreGamma (n + 1)) / 2) ≤
        Real.sqrt ((n + 1 : ℕ) : ℝ) / (8 * Real.log ((n + 1 : ℕ) : ℝ)) := by
    have hlim := (tendsto_rpow_coreGamma_div_log_pow (α := 1 / 2) (by norm_num) 1).comp
      (tendsto_add_atTop_nat 1)
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_ge_atTop 3),
      hlim.eventually_ge_atTop (8 * C)] with n hm3 hge
    let m := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_nat hm3)
    simp only [Function.comp_apply, pow_one] at hge
    have h1 := (le_div_iff₀ hlog_pos).mp hge
    have hpow : (m : ℝ) ^ ((1 - coreGamma m) / 2) * (m : ℝ) ^ ((1 / 2 : ℝ) * coreGamma m) =
        Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]
      congr 1; ring
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hm_pos.le ((1 - coreGamma m) / 2))
    calc C * (m : ℝ) ^ ((1 - coreGamma m) / 2) * (8 * Real.log (m : ℝ))
        = (m : ℝ) ^ ((1 - coreGamma m) / 2) * (8 * C * Real.log (m : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ ((1 - coreGamma m) / 2) * (m : ℝ) ^ ((1 / 2 : ℝ) * coreGamma m) := hmul
      _ = Real.sqrt (m : ℝ) := hpow
  have hmid := (tendsto_add_atTop_nat 1).eventually (eventually_midCore_properties hβ2.le hβ3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ probReal_le_one _)
  filter_upwards [hdom, hmid] with n hdom_n hmid_n
  let m := n + 1
  let W := (canonicalPowerLawFamily hβ2.le hβ3).weights m (Nat.succ_pos n)
  let s := midCoreSource β m (Nat.succ_pos n)
  let t := midCoreTarget β m (Nat.succ_pos n)
  have hst : s ≠ t := (hmid_n (Nat.succ_pos n)).1
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  rcases hG with ⟨hsC, htC, hdegC, hconn, hnadj, hmin⟩
  have hmin_gt : C * (m : ℝ) ^ ((1 - coreGamma m) / 2) <
      (min (vertexDegree G s) (vertexDegree G t) : ℝ) := hdom_n.trans_lt hmin
  refine ⟨hsC, htC, hdegC, hconn, hnadj, ?_, ?_⟩
  · have hdeg_le : min (vertexDegree G s) (vertexDegree G t) ≤
        (pbsRunDefaultClassical G s t).edgeScans :=
      (min_le_left _ _).trans (pbsRunDefaultClassical_edgeScans_ge_degree_left G hst)
    exact hmin_gt.trans_le (by exact_mod_cast hdeg_le)
  · intro E
    have hcost := E.cost_ge_min hst
    rw [card_neighborFinsetClassical, card_neighborFinsetClassical] at hcost
    exact hmin_gt.trans_le (by exact_mod_cast hcost)

/-- **Case-2 Refutation of Theorem 1.1 — Expected Runtime Lower Bound**:
for every $\beta \in (2, 3)$ and every constant $C > 0$, the expected edge-inspection count of
Algorithm 1 (`pbsRunDefaultClassical`) on `(midCoreSource, midCoreTarget)` strictly exceeds
$C n^{(1 - 1/\log\log n)/2}$ for all sufficiently large $n$. -/
theorem theo_main_disproof_expected_runtime {β : ℝ} (hβ2 : 2 < β) (hβ3 : β < 3)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      let m := n + 1
      let W := (canonicalPowerLawFamily hβ2.le hβ3).weights m (Nat.succ_pos n)
      let s := midCoreSource β m (Nat.succ_pos n)
      let t := midCoreTarget β m (Nat.succ_pos n)
      C * (m : ℝ) ^ ((1 - coreGamma m) / 2) <
        ∫ G : SimpleGraph (Fin m),
          ((pbsRunDefaultClassical G s t).edgeScans : ℝ) ∂(chungLuMeasure W) := by
  have h2C := theo_main_disproof_runtime_connected hβ2 hβ3 (2 * C)
  filter_upwards [h2C.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hprob
  let m := n + 1
  let W := (canonicalPowerLawFamily hβ2.le hβ3).weights m (Nat.succ_pos n)
  let s := midCoreSource β m (Nat.succ_pos n)
  let t := midCoreTarget β m (Nat.succ_pos n)
  let B : ℝ := (2 * C) * (m : ℝ) ^ ((1 - coreGamma m) / 2)
  let E : Set (SimpleGraph (Fin m)) :=
    {G : SimpleGraph (Fin m) |
      s ∈ weightCore W ∧ t ∈ weightCore W ∧
      (s ∈ degreeCoreClassical G ∧ t ∈ degreeCoreClassical G) ∧
      (G.induce (weightCore W : Set (Fin m))).Connected ∧
      ¬ G.Adj s t ∧
      B < ((pbsRunDefaultClassical G s t).edgeScans : ℝ) ∧
      ∀ Ex : BidirectionalExpansion (neighborFinsetClassical G) s t,
        B < (biExpandCost (neighborFinsetClassical G) Ex.steps : ℝ)}
  have hB_pos : 0 < B := mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
  have hint_ind : Integrable (E.indicator fun _ : SimpleGraph (Fin m) ↦ B) (chungLuMeasure W) :=
    (integrable_const B).indicator hE_meas
  have hint_f : Integrable (fun G : SimpleGraph (Fin m) ↦
      ((pbsRunDefaultClassical G s t).edgeScans : ℝ)) (chungLuMeasure W) :=
    Integrable.of_finite
  have hle_pt : ∀ G : SimpleGraph (Fin m),
      E.indicator (fun _ ↦ B) G ≤ ((pbsRunDefaultClassical G s t).edgeScans : ℝ) := fun G ↦ by
    by_cases hG : G ∈ E
    · rw [Set.indicator_of_mem hG]
      exact hG.2.2.2.2.2.1.le
    · rw [Set.indicator_of_notMem hG]
      exact Nat.cast_nonneg _
  have hint_le := integral_mono hint_ind hint_f hle_pt
  rw [integral_indicator_const B hE_meas, smul_eq_mul] at hint_le
  have hmul : C * (m : ℝ) ^ ((1 - coreGamma m) / 2) < (chungLuMeasure W).real E * B := by
    have hprob' : (1 / 2 : ℝ) < (chungLuMeasure W).real E := hprob
    have hcalc : (1 / 2 : ℝ) * B = C * (m : ℝ) ^ ((1 - coreGamma m) / 2) := by
      simp only [B]; ring
    nlinarith
  exact hmul.trans_le hint_le

private theorem tendsto_rpow_quarter_div_log_atTop :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))
      atTop atTop := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 4 one_ne_zero
  simp only [one_mul, add_zero] at h1
  have hpos : ∀ᶠ y : ℝ in atTop, 0 < (Real.log y) ^ 4 / y := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    exact div_pos (pow_pos (Real.log_pos hy) 4) (zero_lt_one.trans hy)
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
  have hq : Tendsto (fun y : ℝ ↦ (y / (Real.log y) ^ 4) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp (hinv.congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y _
      simp [inv_div]))
  refine (hq.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_ge_atTop 3)] with n hm3
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans (one_lt_log_nat hm3)
  simp only [Function.comp_apply]
  rw [Real.div_rpow hm_pos.le (pow_nonneg hlog_pos.le 4), ← Real.rpow_natCast,
    ← Real.rpow_mul hlog_pos.le]
  norm_num

/-- **Case-2 Refutation of Theorem 1.1 — Core-Only-Oracle Runtime Lower
Bound**: for every $\beta \in (2, 5/2)$ and every constant $C > 0$, even if a bidirectional search
is given a free oracle exposing ONLY core neighbors `coreNeighbors G (weightCore W)`, on the
connected core pair `(midCoreSource, midCoreTarget)` EVERY `BidirectionalExpansion` inspects
strictly more than $C n^{(1 - 1/\log\log n)/2}$ core edges with high probability. -/
theorem theo_main_disproof_core_oracle_runtime {β : ℝ} (hβ2 : 2 < β) (hβ52 : β < 5 / 2)
    {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦
      let m := n + 1
      let W := (canonicalPowerLawFamily hβ2.le (by linarith)).weights m (Nat.succ_pos n)
      let s := midCoreSource β m (Nat.succ_pos n)
      let t := midCoreTarget β m (Nat.succ_pos n)
      (chungLuMeasure W).real
        {G : SimpleGraph (Fin m) |
          s ∈ weightCore W ∧ t ∈ weightCore W ∧
          (G.induce (weightCore W : Set (Fin m))).Connected ∧
          ¬ G.Adj s t ∧
          ∀ E : BidirectionalExpansion (coreNeighborsClassical G (weightCore W)) s t,
            C * (m : ℝ) ^ ((1 - coreGamma m) / 2) <
              (biExpandCost (coreNeighborsClassical G (weightCore W)) E.steps : ℝ)})
      atTop (𝓝 1) := by
  have hβ3 : β < 3 := by linarith
  let F := canonicalPowerLawFamily hβ2.le hβ3
  rcases core_volume_div_totalWeight_ge hβ2 F with ⟨cVol, hcVol_pos, hvol_ev⟩
  have hbase := connected_core_mid_degree_whp hβ2.le hβ3
  have hbase_fail : Tendsto (fun n : ℕ ↦
      let m := n + 1
      let W := F.weights m (Nat.succ_pos n)
      (chungLuMeasure W).real (midCoreBaseEvent hβ2.le hβ3 n)ᶜ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        1 - (chungLuMeasure (F.weights (n + 1) (Nat.succ_pos n))).real
          (midCoreBaseEvent hβ2.le hβ3 n)) atTop (𝓝 0) := by
      simpa [F, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbase
    refine h1.congr fun n ↦ ?_
    exact (probReal_compl_eq_one_sub (Set.toFinite _).measurableSet).symm
  have hexp_core : Tendsto (fun n : ℕ ↦
      Real.exp (-(cVol / 64 * ((n + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - coreGamma (n + 1) * (β - 2)) /
        Real.log ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have hinner : Tendsto (fun n : ℕ ↦
        cVol / 64 * ((n + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - coreGamma (n + 1) * (β - 2)) /
          Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop := by
      have hsub : ∀ᶠ n : ℕ in atTop,
          cVol / 64 * (((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) ≤
            cVol / 64 * ((n + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - coreGamma (n + 1) * (β - 2)) /
              Real.log ((n + 1 : ℕ) : ℝ) := by
        filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_ge_atTop 3),
          (tendsto_add_atTop_nat 1).eventually
            (tendsto_coreGamma_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))]
          with n hm3 hg
        have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans (one_lt_log_nat hm3)
        rw [mul_div_assoc]
        gcongr
        nlinarith
      have hpow_log : Tendsto (fun n : ℕ ↦
          cVol / 64 * (((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)))
          atTop atTop :=
        tendsto_rpow_quarter_div_log_atTop.const_mul_atTop (by positivity)
      exact tendsto_atTop_mono' atTop hsub hpow_log
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hinner
  let err : ℕ → ℝ := fun n ↦
    (chungLuMeasure (F.weights (n + 1) (Nat.succ_pos n))).real
      (midCoreBaseEvent hβ2.le hβ3 n)ᶜ +
    2 * Real.exp (-(cVol / 64 * ((n + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - coreGamma (n + 1) * (β - 2)) /
      Real.log ((n + 1 : ℕ) : ℝ)))
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using hbase_fail.add (hexp_core.const_mul 2)
  refine tendsto_prob_one_of_compl_le (Eventually.of_forall fun _ ↦ probReal_le_one _) ?_ herr
  have hmid := (tendsto_add_atTop_nat 1).eventually (eventually_midCore_properties hβ2.le hβ3)
  have hvol_ev' := (tendsto_add_atTop_nat 1).eventually hvol_ev
  have h52 : 0 < 5 / 2 - β := by linarith
  have hdom_core : ∀ᶠ n : ℕ in atTop,
      C * ((n + 1 : ℕ) : ℝ) ^ ((1 - coreGamma (n + 1)) / 2) <
        (cVol / 8) * ((n + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - coreGamma (n + 1) * (β - 2)) /
          Real.log ((n + 1 : ℕ) : ℝ) := by
    have hlim := (tendsto_rpow_coreGamma_div_log_pow h52 1).comp (tendsto_add_atTop_nat 1)
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_ge_atTop 3),
      hlim.eventually_gt_atTop (8 * C / cVol)] with n hm3 hgt
    let m := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_nat hm3)
    simp only [Function.comp_apply, pow_one] at hgt
    have h1 : 8 * C / cVol * Real.log (m : ℝ) < (m : ℝ) ^ ((5 / 2 - β) * coreGamma m) :=
      (lt_div_iff₀ hlog_pos).mp hgt
    have hpow : (m : ℝ) ^ ((1 - coreGamma m) / 2) * (m : ℝ) ^ ((5 / 2 - β) * coreGamma m) =
        (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    rw [lt_div_iff₀ hlog_pos]
    have hmul := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hm_pos ((1 - coreGamma m) / 2))
    rw [hpow] at hmul
    have hmul2 := mul_lt_mul_of_pos_left hmul (show (0 : ℝ) < cVol / 8 by positivity)
    have hlhs : cVol / 8 * ((m : ℝ) ^ ((1 - coreGamma m) / 2) *
        (8 * C / cVol * Real.log (m : ℝ))) =
        C * (m : ℝ) ^ ((1 - coreGamma m) / 2) * Real.log (m : ℝ) := by
      field_simp [hcVol_pos.ne']
    linarith
  have hsqrt_small : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        (cVol / 2) * ((n + 1 : ℕ) : ℝ) ^ (-(coreGamma (n + 1) * (β - 2))) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_ge_atTop 3),
      (tendsto_add_atTop_nat 1).eventually
        (tendsto_coreGamma_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))),
      hlim.eventually_ge_atTop (2 / cVol)] with n hm3 hg hge
    let m := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h1 : Real.sqrt (m : ℝ) / (m : ℝ) = (m : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_sub hm_pos]; congr 1; ring
    have h2 : (m : ℝ) ^ (-1 / 2 : ℝ) = (m : ℝ) ^ (-1 / 4 : ℝ) * (m : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    have h3 : (m : ℝ) ^ (-1 / 4 : ℝ) ≤ cVol / 2 := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hm_pos.le,
        inv_le_comm₀ (Real.rpow_pos_of_pos hm_pos _) (by positivity), inv_div]
      exact hge
    have h4 : (m : ℝ) ^ (-1 / 4 : ℝ) ≤ (m : ℝ) ^ (-(coreGamma m * (β - 2))) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by nlinarith)
    rw [h1, h2]
    exact mul_le_mul h3 h4 (Real.rpow_nonneg hm_pos.le _) (by positivity)
  filter_upwards [eventually_ge_atTop (max 4 F.n₀), hmid, hvol_ev', hdom_core, hsqrt_small] with
    n hn hmid_n hvol_n hdom_n hsq_n
  let m := n + 1
  have hmf : F.n₀ ≤ m := (le_max_right 4 F.n₀).trans (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_nat (by omega))
  let W := F.weights m (Nat.succ_pos n)
  let s := midCoreSource β m (Nat.succ_pos n)
  let t := midCoreTarget β m (Nat.succ_pos n)
  rcases hmid_n (Nat.succ_pos n) with ⟨hst, hws_lo, _, hwt_lo, _⟩
  have hvol_frac : cVol * (m : ℝ) ^ (-(coreGamma m * (β - 2))) ≤
      volume W (weightCore W) / totalWeight W := (hvol_n hmf).1
  have hW_ge_m : (m : ℝ) ≤ totalWeight W := by
    rw [← volume_univ, volume_eq_sum]
    calc (m : ℝ) = ∑ _v : Fin m, (1 : ℝ) := by simp
      _ ≤ ∑ v : Fin m, W.weight v := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [canonicalPowerLawFamily_weight]
          exact one_le_canonicalWeightFn (by linarith) (Nat.succ_pos n) v
  -- Core-degree Chernoff bound for any vertex `u` with weight ≥ √m / (2 log m).
  have hcore_deg_prob : ∀ u : Fin m, Real.sqrt (m : ℝ) / (2 * Real.log (m : ℝ)) ≤ W.weight u →
      (chungLuMeasure W).real
        {G : SimpleGraph (Fin m) |
          (incidentCount G u ((weightCore W).erase u) : ℝ) ≤
            (cVol / 8) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) / Real.log (m : ℝ)} ≤
        Real.exp (-(cVol / 64 * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) /
          Real.log (m : ℝ))) := fun u hwu ↦ by
    let T := (weightCore W).erase u
    have huT : u ∉ T := Finset.notMem_erase u _
    let μ : ℝ := ∑ v ∈ T, edgeProb W u v
    have hμ_eq : μ = W.weight u * volume W T / totalWeight W := by
      simp only [μ, edgeProb_eq, ← Finset.sum_div, ← Finset.mul_sum, volume_eq_sum]
    have hvol_er : volume W (weightCore W) - W.weight u ≤ volume W T := by
      rw [volume_eq_sum, volume_eq_sum]
      dsimp only [T]
      by_cases hu : u ∈ weightCore W
      · rw [Finset.sum_erase_eq_sub hu]
      · rw [Finset.erase_eq_of_notMem hu]; linarith [W.weight_nonneg u]
    have hwu_div_W : W.weight u / totalWeight W ≤ Real.sqrt (m : ℝ) / (m : ℝ) := by
      have hw_le : W.weight u ≤ Real.sqrt (m : ℝ) := by
        rw [canonicalPowerLawFamily_weight]
        exact canonicalWeightFn_le_sqrt β m u
      calc W.weight u / totalWeight W ≤ Real.sqrt (m : ℝ) / totalWeight W :=
            div_le_div_of_nonneg_right hw_le (totalWeight_pos W).le
        _ ≤ Real.sqrt (m : ℝ) / (m : ℝ) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hm_pos hW_ge_m
    have hfrac_er : (cVol / 2) * (m : ℝ) ^ (-(coreGamma m * (β - 2))) ≤
        volume W T / totalWeight W := by
      have h1 : volume W (weightCore W) / totalWeight W - W.weight u / totalWeight W ≤
          volume W T / totalWeight W := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right hvol_er (totalWeight_pos W).le
      linarith
    have hμ_ge : (cVol / 4) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) / Real.log (m : ℝ) ≤
        μ := by
      have hpow : Real.sqrt (m : ℝ) * (m : ℝ) ^ (-(coreGamma m * (β - 2))) =
          (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos, ← sub_eq_add_neg]
      have hmul : (Real.sqrt (m : ℝ) / (2 * Real.log (m : ℝ))) *
          ((cVol / 2) * (m : ℝ) ^ (-(coreGamma m * (β - 2)))) ≤
          W.weight u * (volume W T / totalWeight W) :=
        mul_le_mul hwu hfrac_er
          (mul_nonneg (by positivity) (Real.rpow_nonneg hm_pos.le _)) (W.weight_nonneg u)
      have hsimp : (Real.sqrt (m : ℝ) / (2 * Real.log (m : ℝ))) *
          ((cVol / 2) * (m : ℝ) ^ (-(coreGamma m * (β - 2)))) =
          (cVol / 4) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) / Real.log (m : ℝ) := by
        rw [← hpow]; ring
      have hμ_eq' : W.weight u * (volume W T / totalWeight W) = μ := by
        rw [hμ_eq]; ring
      linarith
    have hsub : {G : SimpleGraph (Fin m) |
        (incidentCount G u T : ℝ) ≤
          (cVol / 8) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) / Real.log (m : ℝ)} ⊆
        {G : SimpleGraph (Fin m) | (incidentCount G u T : ℝ) ≤ μ / 2} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      have h2 : (cVol / 8) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) / Real.log (m : ℝ) =
          ((cVol / 4) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) / Real.log (m : ℝ)) / 2 :=
        by ring
      linarith
    have hch := chungLu_incident_lower_chernoff W u T huT
    calc (chungLuMeasure W).real
          {G : SimpleGraph (Fin m) |
            (incidentCount G u T : ℝ) ≤
              (cVol / 8) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) / Real.log (m : ℝ)}
        ≤ (chungLuMeasure W).real
            {G : SimpleGraph (Fin m) | (incidentCount G u T : ℝ) ≤ μ / 2} :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ Real.exp (-μ / 8) := hch
      _ ≤ Real.exp (-(cVol / 64 * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) /
            Real.log (m : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have h16 : cVol / 64 * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) /
              Real.log (m : ℝ) =
              ((cVol / 4) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) /
                Real.log (m : ℝ)) / 16 := by ring
          have hnn : 0 ≤ (cVol / 4) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) /
              Real.log (m : ℝ) :=
            div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hm_pos.le _)) hlog_pos.le
          linarith
  let goodEv : Set (SimpleGraph (Fin m)) :=
    {G : SimpleGraph (Fin m) |
      s ∈ weightCore W ∧ t ∈ weightCore W ∧
      (G.induce (weightCore W : Set (Fin m))).Connected ∧
      ¬ G.Adj s t ∧
      ∀ E : BidirectionalExpansion (coreNeighborsClassical G (weightCore W)) s t,
        C * (m : ℝ) ^ ((1 - coreGamma m) / 2) <
          (biExpandCost (coreNeighborsClassical G (weightCore W)) E.steps : ℝ)}
  let badBase : Set (SimpleGraph (Fin m)) := (midCoreBaseEvent hβ2.le hβ3 n)ᶜ
  let badS : Set (SimpleGraph (Fin m)) :=
    {G | (incidentCount G s ((weightCore W).erase s) : ℝ) ≤
      (cVol / 8) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) / Real.log (m : ℝ)}
  let badT : Set (SimpleGraph (Fin m)) :=
    {G | (incidentCount G t ((weightCore W).erase t) : ℝ) ≤
      (cVol / 8) * (m : ℝ) ^ ((1 / 2 : ℝ) - coreGamma m * (β - 2)) / Real.log (m : ℝ)}
  have hcompl_sub : goodEvᶜ ⊆ badBase ∪ badS ∪ badT := by
    intro G hG
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hb, hs_ok⟩, ht_ok⟩
    simp only [badBase, badS, badT, midCoreBaseEvent, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_not, not_le] at hb hs_ok ht_ok
    apply hG
    refine ⟨hb.1, hb.2.1, hb.2.2.2.1, hb.2.2.2.2.1, fun E ↦ ?_⟩
    have hcost := E.cost_ge_min hst
    rw [card_coreNeighborsClassical, card_coreNeighborsClassical] at hcost
    have hmin_gt : C * (m : ℝ) ^ ((1 - coreGamma m) / 2) <
        (min (incidentCount G s ((weightCore W).erase s))
          (incidentCount G t ((weightCore W).erase t)) : ℝ) :=
      lt_min (hdom_n.trans hs_ok) (hdom_n.trans ht_ok)
    exact hmin_gt.trans_le (by exact_mod_cast hcost)
  have hbad_le : (chungLuMeasure W).real (badBase ∪ badS ∪ badT) ≤ err n := by
    have hu1 := measureReal_union_le (μ := chungLuMeasure W) (badBase ∪ badS) badT
    have hu2 := measureReal_union_le (μ := chungLuMeasure W) badBase badS
    have hS := hcore_deg_prob s hws_lo
    have hT := hcore_deg_prob t hwt_lo
    simp only [err]
    linarith
  have hge := probReal_compl_ge (μ := chungLuMeasure W)
    (Set.toFinite goodEv).measurableSet hcompl_sub
  exact (sub_le_sub_left hbad_le 1).trans hge

/-- **Case-2 Refutation of Theorem 1.2 (`\label{theo:preproc}`, `main.tex`, lines 502–504) —
Connected-Core Query-Time Lower Bound**: for every $\beta \in [2, 3)$ and every constant $C > 0$,
on `canonicalPowerLawFamily` (inhabiting all Section 2 standing hypotheses), on the connected
core pair `(midCoreSource, midCoreTarget)`, literal Algorithm 1 (`pbsRunDefaultClassical`) and
EVERY vertex-expanding bidirectional search inspect strictly more than $n^{C / \log\log n}$
neighbors with probability tending to $1$ — contradicting the claimed $n^{\Theta(1/\log\log n)}$
query time of Algorithm 1. -/
theorem theo_preproc_disproof_pruning_runtime {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3)
    {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦
      let m := n + 1
      let W := (canonicalPowerLawFamily hβ2 hβ3).weights m (Nat.succ_pos n)
      let s := midCoreSource β m (Nat.succ_pos n)
      let t := midCoreTarget β m (Nat.succ_pos n)
      (chungLuMeasure W).real
        {G : SimpleGraph (Fin m) |
          s ∈ weightCore W ∧ t ∈ weightCore W ∧
          (s ∈ degreeCoreClassical G ∧ t ∈ degreeCoreClassical G) ∧
          (G.induce (weightCore W : Set (Fin m))).Connected ∧
          ¬ G.Adj s t ∧
          (m : ℝ) ^ (C * coreGamma m) < ((pbsRunDefaultClassical G s t).edgeScans : ℝ) ∧
          ∀ E : BidirectionalExpansion (neighborFinsetClassical G) s t,
            (m : ℝ) ^ (C * coreGamma m) <
              (biExpandCost (neighborFinsetClassical G) E.steps : ℝ)})
      atTop (𝓝 1) := by
  have hbase := connected_core_mid_degree_whp hβ2 hβ3
  have hdom : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) : ℝ) ^ (C * coreGamma (n + 1)) ≤
        Real.sqrt ((n + 1 : ℕ) : ℝ) / (8 * Real.log ((n + 1 : ℕ) : ℝ)) := by
    have hpow4 : Tendsto (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / (8 * Real.log ((n + 1 : ℕ) : ℝ))) atTop atTop :=
      (tendsto_rpow_quarter_div_log_atTop.const_mul_atTop
        (show (0 : ℝ) < 1 / 8 by norm_num)).congr fun n ↦ by ring
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_ge_atTop 3),
      (tendsto_add_atTop_nat 1).eventually
        (tendsto_coreGamma_zero.eventually
          (Iio_mem_nhds (show (0 : ℝ) < 1 / (4 * C) by positivity))),
      hpow4.eventually_ge_atTop 1] with n hm3 hg hge
    let m := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_nat hm3)
    have hCg : C * coreGamma m ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hg.le hC.le
      have hsimp : C * (1 / (4 * C)) = 1 / 4 := by field_simp [hC.ne']
      linarith
    have h1 : (m : ℝ) ^ (C * coreGamma m) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 hCg
    have h2 : 8 * Real.log (m : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
      (one_le_div (by positivity)).mp hge
    rw [le_div_iff₀ (by positivity), Real.sqrt_eq_rpow]
    calc (m : ℝ) ^ (C * coreGamma m) * (8 * Real.log (m : ℝ))
        ≤ (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg hm_pos.le _)
      _ = (m : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
  have hmid := (tendsto_add_atTop_nat 1).eventually (eventually_midCore_properties hβ2 hβ3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ probReal_le_one _)
  filter_upwards [hdom, hmid] with n hdom_n hmid_n
  let m := n + 1
  let W := (canonicalPowerLawFamily hβ2 hβ3).weights m (Nat.succ_pos n)
  let s := midCoreSource β m (Nat.succ_pos n)
  let t := midCoreTarget β m (Nat.succ_pos n)
  have hst : s ≠ t := (hmid_n (Nat.succ_pos n)).1
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  rcases hG with ⟨hsC, htC, hdegC, hconn, hnadj, hmin⟩
  have hmin_gt : (m : ℝ) ^ (C * coreGamma m) <
      (min (vertexDegree G s) (vertexDegree G t) : ℝ) := hdom_n.trans_lt hmin
  refine ⟨hsC, htC, hdegC, hconn, hnadj, ?_, ?_⟩
  · have hdeg_le : min (vertexDegree G s) (vertexDegree G t) ≤
        (pbsRunDefaultClassical G s t).edgeScans :=
      (min_le_left _ _).trans (pbsRunDefaultClassical_edgeScans_ge_degree_left G hst)
    exact hmin_gt.trans_le (by exact_mod_cast hdeg_le)
  · intro E
    have hcost := E.cost_ge_min hst
    rw [card_neighborFinsetClassical, card_neighborFinsetClassical] at hcost
    exact hmin_gt.trans_le (by exact_mod_cast hcost)

end ConnectedCoreRuntimeDisproofs

end Papers.arxiv_2608_19538
