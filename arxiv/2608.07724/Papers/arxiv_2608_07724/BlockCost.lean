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
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost Analysis of the Block-Recursive Algorithm

This module formalizes Section 4.2 (cost analysis of the block-recursive Bruhat / $LEU$
decomposition algorithm, `main.tex:287-506`, Figure 2) of Evtushevskaya-Konovalova and Tiskin
(`arXiv:2608.07724`).

## Main definitions

- `blockDagRec`: the 2D recursion DAG recurrence
  $F(d + 1, \mu, \lambda) = 2 F(d, \mu - 1, \lambda) + F(d, \mu - 1, \lambda - 1) + f(\mu, \lambda)$
  with leaf cost $g(\mu, \lambda)$ (`main.tex:322-326`).
- `blockDagPaths`: path multiplicity $\binom{i}{j} 2^j$ to vertex $(\mu - i, \lambda - (i - j))$
  at level $i$ (`main.tex:403`).
- `blockCommRatio`: per-level communication geometric ratio $2^{-4/3}(1 + 2^{1/3})$
  (`main.tex:427`).
- `blockAlphaMin`, `blockAlphaMax`: trade-off thresholds $\alpha_{\min} = 1 / (3 - \log_2 3)$ and
  $\alpha_{\max} = 2 / (3(2 - \log_2 3))$ (`main.tex:488, 499`).
- `blockRecursiveBSPSchedule`: explicit recursive `BSPSchedule (2 ^ ℓ)` implementing the
  Section 4.1–4.2 parallel control flow (`2` full-$q$ recursive calls, `1` parallel `parSplit`
  pair on $q/2$ processors each, plus dense BSP updates).

## Main results

- `blockDagRec_eq_sum`: exact path-multiplicity expansion of `blockDagRec` into inner vertices
  (levels $0 \le i < d$) and leaves (level $d$) (`main.tex:397-403`).
- `blockWorkLevelSum`, `blockCommLevelSum`, `blockSyncTotal`: exact level-by-level sums for work
  ($2^{3\mu - \lambda - i}$), communication ($2^{2\mu - 2\lambda/3} r_H^i$), and synchronization
  ($(3^{d+1} - 1)/2$) (`main.tex:408-434`).
- `logb_two_three_bounds`, `blockAlphaMin_bounds`, `blockAlphaMax_bounds`: rigorous rational
  enclosures $0.70 < \alpha_{\min} < 0.71$ and $1.60 < \alpha_{\max} < 1.61$ (noting that
  `main.tex:499` prints $\alpha_{\max} \approx 1.59$ while the exact formula exceeds $1.60$).
- `blockRecursive_cost_tradeoff`, `blockRecursive_cost_isBigO_mid`,
  `blockRecursive_cost_isBigO_high`: full work/communication/synchronization bounds and
  `Asymptotics.IsBigO` trade-off across $\alpha \in [\alpha_{\min}, \alpha_{\max}]$ and
  $\alpha \ge \alpha_{\max}$ (`main.tex:488-506`).
- `blockRecursiveBSPSchedule_totalWork_le`, `blockRecursiveBSPSchedule_totalComm_le`,
  `blockRecursiveBSPSchedule_supersteps_eq`: exact connection between the recursive `BSPSchedule`
  and `blockDagRec`.
-/

public section

namespace Papers.arxiv_2608_07724

open Finset Asymptotics Filter

/-! ### 2D Recursion DAG and Exact Path-Multiplicity Expansion (`main.tex:312-403`) -/

/-- General 2D recursion DAG recurrence (`main.tex:322-326`) with depth `d`, inner vertex cost
`f μ lam`, and leaf cost `g μ lam`:
$F(d + 1, \mu, \lambda) = 2 F(d, \mu - 1, \lambda) + F(d, \mu - 1, \lambda - 1) + f(\mu, \lambda)$.
-/
def blockDagRec (d : ℕ) (f g : ℤ → ℤ → ℝ) (μ lam : ℤ) : ℝ :=
  match d with
  | 0 => g μ lam
  | d + 1 =>
      2 * blockDagRec d f g (μ - 1) lam +
      blockDagRec d f g (μ - 1) (lam - 1) + f μ lam

lemma blockDagRec_zero (f g : ℤ → ℤ → ℝ) (μ lam : ℤ) :
    blockDagRec 0 f g μ lam = g μ lam := by
  rfl

lemma blockDagRec_succ (d : ℕ) (f g : ℤ → ℤ → ℝ) (μ lam : ℤ) :
    blockDagRec (d + 1) f g μ lam =
      2 * blockDagRec d f g (μ - 1) lam +
      blockDagRec d f g (μ - 1) (lam - 1) + f μ lam := by
  rfl

/-- Number of directed paths from the root to vertex `(μ - i, lam - (i - j))` at level `i` with
`j` vertical (doubled) edges and `i - j` diagonal (single) edges (`main.tex:403`):
$r(v) = \binom{i}{j} 2^j$. -/
def blockDagPaths (i j : ℕ) : ℕ :=
  Nat.choose i j * 2 ^ j

lemma blockDagPaths_zero_zero : blockDagPaths 0 0 = 1 := by
  simp [blockDagPaths]

lemma blockDagPaths_sum (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), (blockDagPaths i j : ℝ)) = (3 : ℝ) ^ i := by
  have h := (add_pow (2 : ℝ) 1 i).symm
  norm_num at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [blockDagPaths, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma blockDag_level_step (i : ℕ) (h : ℕ → ℝ) :
    2 * (∑ j ∈ Finset.range (i + 1), (blockDagPaths i j : ℝ) * h (j + 1)) +
    (∑ j ∈ Finset.range (i + 1), (blockDagPaths i j : ℝ) * h j) =
      ∑ j ∈ Finset.range (i + 2), (blockDagPaths (i + 1) j : ℝ) * h j := by
  rw [Finset.sum_range_succ' (fun j ↦ (blockDagPaths (i + 1) j : ℝ) * h j) (i + 1)]
  rw [Finset.sum_range_succ' (fun j ↦ (blockDagPaths i j : ℝ) * h j) i]
  have hpad : (∑ j ∈ Finset.range i, (blockDagPaths i (j + 1) : ℝ) * h (j + 1)) =
      ∑ j ∈ Finset.range (i + 1), (blockDagPaths i (j + 1) : ℝ) * h (j + 1) := by
    rw [Finset.sum_range_succ]
    simp [blockDagPaths]
  rw [hpad, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  have h0 : (blockDagPaths i 0 : ℝ) * h 0 = (blockDagPaths (i + 1) 0 : ℝ) * h 0 := by
    simp [blockDagPaths]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [blockDagPaths, Nat.choose_succ_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat, pow_succ]
  ring

/-- **Exact DAG Expansion** (`main.tex:397-403`): unwinding `blockDagRec` to depth `d` expresses
the total cost as the path-multiplicity-weighted sum over inner vertices (levels `0..d-1`) plus
leaf vertices (level `d`). -/
theorem blockDagRec_eq_sum (d : ℕ) (f g : ℤ → ℤ → ℝ) (μ lam : ℤ) :
    blockDagRec d f g μ lam =
      (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (i + 1),
        (blockDagPaths i j : ℝ) * f (μ - i) (lam - (i - j : ℕ))) +
      (∑ j ∈ Finset.range (d + 1),
        (blockDagPaths d j : ℝ) * g (μ - d) (lam - (d - j : ℕ))) := by
  induction d generalizing μ lam with
  | zero =>
    simp [blockDagRec_zero, blockDagPaths]
  | succ d ih =>
    rw [blockDagRec_succ, ih (μ - 1) lam, ih (μ - 1) (lam - 1)]
    have hinner :
        2 * (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (i + 1),
              (blockDagPaths i j : ℝ) * f (μ - 1 - i) (lam - (i - j : ℕ))) +
        (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (i + 1),
              (blockDagPaths i j : ℝ) * f (μ - 1 - i) (lam - 1 - (i - j : ℕ))) +
        f μ lam =
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (i + 1),
          (blockDagPaths i j : ℝ) * f (μ - i) (lam - (i - j : ℕ)) := by
      rw [Finset.sum_range_succ' (fun i ↦ ∑ j ∈ Finset.range (i + 1),
            (blockDagPaths i j : ℝ) * f (μ - i) (lam - (i - j : ℕ))) d]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have h0 : f μ lam = ∑ j ∈ Finset.range 1,
          (blockDagPaths 0 j : ℝ) * f (μ - (0 : ℕ)) (lam - ((0 - j : ℕ) : ℤ)) := by
        simp [blockDagPaths]
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hstep := blockDag_level_step i
        (fun j ↦ f (μ - ((i + 1 : ℕ) : ℤ)) (lam - (((i + 1) - j : ℕ) : ℤ)))
      rw [← hstep]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hμ : μ - 1 - (i : ℤ) = μ - ((i + 1 : ℕ) : ℤ) := by push_cast; ring
        have hsub : (i + 1) - (j + 1) = i - j := by omega
        rw [hμ, hsub]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hμ : μ - 1 - (i : ℤ) = μ - ((i + 1 : ℕ) : ℤ) := by push_cast; ring
        have hlam : lam - 1 - ((i - j : ℕ) : ℤ) = lam - (((i + 1) - j : ℕ) : ℤ) := by
          have : (i + 1) - j = (i - j) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hμ, hlam]
    have hleaf :
        2 * (∑ j ∈ Finset.range (d + 1),
              (blockDagPaths d j : ℝ) * g (μ - 1 - d) (lam - (d - j : ℕ))) +
        (∑ j ∈ Finset.range (d + 1),
              (blockDagPaths d j : ℝ) * g (μ - 1 - d) (lam - 1 - (d - j : ℕ))) =
        ∑ j ∈ Finset.range (d + 2),
          (blockDagPaths (d + 1) j : ℝ) *
            g (μ - ((d + 1 : ℕ) : ℤ)) (lam - (((d + 1) - j : ℕ) : ℤ)) := by
      have hstep := blockDag_level_step d
        (fun j ↦ g (μ - ((d + 1 : ℕ) : ℤ)) (lam - (((d + 1) - j : ℕ) : ℤ)))
      rw [← hstep]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hμ : μ - 1 - (d : ℤ) = μ - ((d + 1 : ℕ) : ℤ) := by push_cast; ring
        have hsub : (d + 1) - (j + 1) = d - j := by omega
        rw [hμ, hsub]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hμ : μ - 1 - (d : ℤ) = μ - ((d + 1 : ℕ) : ℤ) := by push_cast; ring
        have hlam : lam - 1 - ((d - j : ℕ) : ℤ) = lam - (((d + 1) - j : ℕ) : ℤ) := by
          have : (d + 1) - j = (d - j) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hμ, hlam]
    linarith

lemma blockDagRec_mono {d : ℕ} {f₁ f₂ g₁ g₂ : ℤ → ℤ → ℝ}
    (hf : ∀ μ lam, f₁ μ lam ≤ f₂ μ lam) (hg : ∀ μ lam, g₁ μ lam ≤ g₂ μ lam) (μ lam : ℤ) :
    blockDagRec d f₁ g₁ μ lam ≤ blockDagRec d f₂ g₂ μ lam := by
  induction d generalizing μ lam with
  | zero => exact hg μ lam
  | succ d ih =>
    simp only [blockDagRec_succ]
    have h1 := ih (μ - 1) lam
    have h2 := ih (μ - 1) (lam - 1)
    have h3 := hf μ lam
    linarith

lemma blockDagRec_smul (c : ℝ) (d : ℕ) (f g : ℤ → ℤ → ℝ) (μ lam : ℤ) :
    blockDagRec d (fun a b ↦ c * f a b) (fun a b ↦ c * g a b) μ lam =
      c * blockDagRec d f g μ lam := by
  induction d generalizing μ lam with
  | zero => rfl
  | succ d ih =>
    simp only [blockDagRec_succ, ih]
    ring

/-! ### Exact Level Sums for Work, Communication, and Synchronization (`main.tex:405-434`) -/

/-- Exact level-$i$ computation sum (`main.tex:408-413`):
$\tilde{W}_i = \sum_{j=0}^i \binom{i}{j} 2^j \cdot 2^{3(\mu - i) - (\lambda - (i - j))}$
equals $2^{3\mu - \lambda} \cdot 2^{-i}$. -/
theorem blockWorkLevelSum (μ lam : ℤ) (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1),
      (blockDagPaths i j : ℝ) * (2 : ℝ) ^ (3 * (μ - i) - (lam - ((i - j : ℕ) : ℤ)))) =
      (2 : ℝ) ^ (3 * μ - lam) * ((1 / 2 : ℝ) ^ i) := by
  have hterm : ∀ j ∈ Finset.range (i + 1),
      (blockDagPaths i j : ℝ) * (2 : ℝ) ^ (3 * (μ - i) - (lam - ((i - j : ℕ) : ℤ))) =
        (Nat.choose i j : ℝ) * ((2 : ℝ) ^ (3 * μ - lam) * ((2 : ℝ) ^ (-(2 * (i : ℤ))))) := by
    intro j hj
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [blockDagPaths, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_assoc]
    congr 1
    rw [← zpow_natCast (2 : ℝ) j, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    have hsub : ((i - j : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) := Int.ofNat_sub hj'
    rw [hsub]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hchoose : (∑ j ∈ Finset.range (i + 1), (Nat.choose i j : ℝ)) = (2 : ℝ) ^ i := by
    have h := (add_pow (1 : ℝ) 1 i).symm
    norm_num at h
    simpa [one_pow] using h
  rw [hchoose]
  have hpow : (2 : ℝ) ^ i * (2 : ℝ) ^ (-(2 * (i : ℤ))) = (1 / 2 : ℝ) ^ i := by
    rw [← zpow_natCast (2 : ℝ) i, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (i : ℤ) + -(2 * (i : ℤ)) = -(i : ℤ) := by ring
    rw [hexp, zpow_neg, zpow_natCast, one_div, inv_pow]
  calc (2 : ℝ) ^ i * ((2 : ℝ) ^ (3 * μ - lam) * (2 : ℝ) ^ (-(2 * (i : ℤ))))
      = (2 : ℝ) ^ (3 * μ - lam) * ((2 : ℝ) ^ i * (2 : ℝ) ^ (-(2 * (i : ℤ)))) := by ring
    _ = (2 : ℝ) ^ (3 * μ - lam) * (1 / 2 : ℝ) ^ i := by rw [hpow]

/-- Geometric bound on the inner-vertex work sum across `d` levels (`main.tex:417, 462`):
$\sum_{i=0}^{d-1} \tilde{W}_i \le 2 \cdot 2^{3\mu - \lambda}$. -/
theorem blockWorkInnerSum_le (μ lam : ℤ) (d : ℕ) :
    (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (i + 1),
      (blockDagPaths i j : ℝ) * (2 : ℝ) ^ (3 * (μ - i) - (lam - ((i - j : ℕ) : ℤ)))) ≤
      2 * (2 : ℝ) ^ (3 * μ - lam) := by
  have hrew : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (i + 1),
      (blockDagPaths i j : ℝ) * (2 : ℝ) ^ (3 * (μ - i) - (lam - ((i - j : ℕ) : ℤ)))) =
      (2 : ℝ) ^ (3 * μ - lam) * ∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ blockWorkLevelSum μ lam i
  rw [hrew]
  have hgeom : (∑ i ∈ Finset.range d, (1 / 2 : ℝ) ^ i) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d := by positivity
    have hdiv : ((1 / 2 : ℝ) ^ d - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ d := by ring
    linarith
  have hbase : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * μ - lam) := by positivity
  nlinarith

/-- Per-level geometric decay ratio for communication cost (`main.tex:427`):
$r_H = 2^{-4/3}(1 + 2^{1/3}) \approx 0.8968 < 9/10 < 1$. -/
noncomputable def blockCommRatio : ℝ :=
  (2 : ℝ) ^ (-(4 : ℝ) / 3) * (1 + (2 : ℝ) ^ ((1 : ℝ) / 3))

private lemma cbrt_two_bounds :
    (1259 : ℝ) / 1000 < (2 : ℝ) ^ ((1 : ℝ) / 3) ∧ (2 : ℝ) ^ ((1 : ℝ) / 3) < 126 / 100 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hcube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  constructor
  · by_contra hle
    push Not at hle
    have h3 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ ((1259 : ℝ) / 1000) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hpos.le hle 3
    rw [hcube] at h3
    norm_num at h3
  · by_contra hge
    push Not at hge
    have h3 : ((126 : ℝ) / 100) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hge 3
    rw [hcube] at h3
    norm_num at h3

lemma blockCommRatio_pos : 0 < blockCommRatio := by
  unfold blockCommRatio
  positivity

/-- Rigorous numeric enclosure for `blockCommRatio` (`main.tex:427` approximates $0.89$):
$89 / 100 < r_H < 9 / 10$. -/
theorem blockCommRatio_bounds :
    (89 : ℝ) / 100 < blockCommRatio ∧ blockCommRatio < 9 / 10 := by
  obtain ⟨hlo, hhi⟩ := cbrt_two_bounds
  have h43 : (2 : ℝ) ^ (-(4 : ℝ) / 3) = (2 * (2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
    have hneg : -(4 : ℝ) / 3 = -((4 : ℝ) / 3) := by ring
    rw [hneg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    have hsplit : (4 : ℝ) / 3 = 1 + 1 / 3 := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  unfold blockCommRatio
  rw [h43, inv_mul_eq_div]
  have hden_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  constructor
  · rw [lt_div_iff₀ hden_pos]; linarith
  · rw [div_lt_iff₀ hden_pos]; linarith

/-- Exact level-$i$ communication sum (`main.tex:422-423`):
$\tilde{H}_i = \sum_{j=0}^i \binom{i}{j} 2^j \cdot 2^{2(\mu - i) - \frac{2}{3}(\lambda - (i - j))}$
equals $2^{2\mu - \frac{2}{3}\lambda} \cdot r_H^i$. -/
theorem blockCommLevelSum (μ lam : ℤ) (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1),
      (blockDagPaths i j : ℝ) *
        (2 : ℝ) ^ (2 * ((μ - i : ℤ) : ℝ) - (2 / 3 : ℝ) * ((lam - ((i - j : ℕ) : ℤ) : ℤ) : ℝ))) =
      (2 : ℝ) ^ (2 * (μ : ℝ) - (2 / 3 : ℝ) * (lam : ℝ)) * blockCommRatio ^ i := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hterm : ∀ j ∈ Finset.range (i + 1),
      (blockDagPaths i j : ℝ) *
        (2 : ℝ) ^ (2 * ((μ - i : ℤ) : ℝ) - (2 / 3 : ℝ) * ((lam - ((i - j : ℕ) : ℤ) : ℤ) : ℝ)) =
      (2 : ℝ) ^ (2 * (μ : ℝ) - (2 / 3 : ℝ) * (lam : ℝ)) *
        ((2 : ℝ) ^ (-(4 : ℝ) / 3)) ^ i *
        ((Nat.choose i j : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ j) := by
    intro j hj
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [blockDagPaths, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hsub : ((lam - ((i - j : ℕ) : ℤ) : ℤ) : ℝ) = (lam : ℝ) - ((i : ℝ) - (j : ℝ)) := by
      have : ((i - j : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) := Int.ofNat_sub hj'
      rw [this]; push_cast; ring
    have hμsub : ((μ - i : ℤ) : ℝ) = (μ : ℝ) - (i : ℝ) := by push_cast; ring
    rw [hsub, hμsub]
    have hlhs : (2 : ℝ) ^ j * (2 : ℝ) ^ (2 * ((μ : ℝ) - (i : ℝ)) -
        2 / 3 * ((lam : ℝ) - ((i : ℝ) - (j : ℝ)))) =
        (2 : ℝ) ^ ((j : ℝ) + (2 * ((μ : ℝ) - (i : ℝ)) -
          2 / 3 * ((lam : ℝ) - ((i : ℝ) - (j : ℝ))))) := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_add h2pos]
    have hrhs : (2 : ℝ) ^ (2 * (μ : ℝ) - 2 / 3 * (lam : ℝ)) *
        ((2 : ℝ) ^ (-(4 : ℝ) / 3)) ^ i * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ j =
        (2 : ℝ) ^ ((2 * (μ : ℝ) - 2 / 3 * (lam : ℝ)) +
          (-(4 : ℝ) / 3) * (i : ℝ) + ((1 : ℝ) / 3) * (j : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(4 : ℝ) / 3)) i,
        ← Real.rpow_mul h2pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) j,
        ← Real.rpow_mul h2pos.le,
        ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
    have hexp : (j : ℝ) + (2 * ((μ : ℝ) - (i : ℝ)) - 2 / 3 * ((lam : ℝ) - ((i : ℝ) - (j : ℝ)))) =
        (2 * (μ : ℝ) - 2 / 3 * (lam : ℝ)) + (-(4 : ℝ) / 3) * (i : ℝ) + ((1 : ℝ) / 3) * (j : ℝ) := by
      ring
    calc (Nat.choose i j : ℝ) * (2 : ℝ) ^ j *
          (2 : ℝ) ^ (2 * ((μ : ℝ) - (i : ℝ)) - 2 / 3 * ((lam : ℝ) - ((i : ℝ) - (j : ℝ))))
        = (Nat.choose i j : ℝ) * ((2 : ℝ) ^ j *
          (2 : ℝ) ^ (2 * ((μ : ℝ) - (i : ℝ)) - 2 / 3 * ((lam : ℝ) - ((i : ℝ) - (j : ℝ))))) := by
          ring
      _ = (Nat.choose i j : ℝ) *
          ((2 : ℝ) ^ (2 * (μ : ℝ) - 2 / 3 * (lam : ℝ)) *
            ((2 : ℝ) ^ (-(4 : ℝ) / 3)) ^ i * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ j) := by
          rw [hlhs, hrhs, hexp]
      _ = (2 : ℝ) ^ (2 * (μ : ℝ) - 2 / 3 * (lam : ℝ)) *
          ((2 : ℝ) ^ (-(4 : ℝ) / 3)) ^ i *
          ((Nat.choose i j : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ j) := by
          ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom : (∑ j ∈ Finset.range (i + 1),
      (Nat.choose i j : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ j) =
      (1 + (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ i := by
    have h := (add_pow ((2 : ℝ) ^ ((1 : ℝ) / 3)) 1 i).symm
    rw [add_comm ((2 : ℝ) ^ ((1 : ℝ) / 3)) 1] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [one_pow, mul_one]
    ring
  rw [hbinom, mul_assoc, ← mul_pow]
  rfl

/-- Geometric bound on the inner-vertex communication sum across `d` levels (`main.tex:427, 463`):
$\sum_{i=0}^{d-1} \tilde{H}_i \le 10 \cdot 2^{2\mu - \frac{2}{3}\lambda}$. -/
theorem blockCommInnerSum_le (μ lam : ℤ) (d : ℕ) :
    (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (i + 1),
      (blockDagPaths i j : ℝ) *
        (2 : ℝ) ^ (2 * ((μ - i : ℤ) : ℝ) - (2 / 3 : ℝ) * ((lam - ((i - j : ℕ) : ℤ) : ℤ) : ℝ))) ≤
      10 * (2 : ℝ) ^ (2 * (μ : ℝ) - (2 / 3 : ℝ) * (lam : ℝ)) := by
  have hrew : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (i + 1),
      (blockDagPaths i j : ℝ) *
        (2 : ℝ) ^ (2 * ((μ - i : ℤ) : ℝ) - (2 / 3 : ℝ) * ((lam - ((i - j : ℕ) : ℤ) : ℤ) : ℝ))) =
      (2 : ℝ) ^ (2 * (μ : ℝ) - (2 / 3 : ℝ) * (lam : ℝ)) *
        ∑ i ∈ Finset.range d, blockCommRatio ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ blockCommLevelSum μ lam i
  rw [hrew]
  have hlt : blockCommRatio < 9 / 10 := blockCommRatio_bounds.2
  have hpos : 0 ≤ blockCommRatio := blockCommRatio_pos.le
  have hgeom : (∑ i ∈ Finset.range d, blockCommRatio ^ i) ≤ 10 := by
    have hle : (∑ i ∈ Finset.range d, blockCommRatio ^ i) ≤
        ∑ i ∈ Finset.range d, (9 / 10 : ℝ) ^ i :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hpos hlt.le i
    have h9 : (∑ i ∈ Finset.range d, (9 / 10 : ℝ) ^ i) ≤ 10 := by
      rw [geom_sum_eq (by norm_num : (9 / 10 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ d := by positivity
      have hdiv : ((9 / 10 : ℝ) ^ d - 1) / (9 / 10 - 1) = 10 - 10 * (9 / 10 : ℝ) ^ d := by ring
      linarith
    exact hle.trans h9
  have hbase : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (μ : ℝ) - (2 / 3 : ℝ) * (lam : ℝ)) := by positivity
  nlinarith

/-- Exact synchronization count (`main.tex:433, 468, 485`):
for unit per-vertex synchronization cost, `blockDagRec d 1 1 = (3^(d+1) - 1) / 2`. -/
theorem blockSyncTotal (d : ℕ) (μ lam : ℤ) :
    blockDagRec d (fun _ _ ↦ 1) (fun _ _ ↦ 1) μ lam = ((3 : ℝ) ^ (d + 1) - 1) / 2 := by
  induction d generalizing μ lam with
  | zero => norm_num [blockDagRec_zero]
  | succ d ih =>
    rw [blockDagRec_succ, ih (μ - 1) lam, ih (μ - 1) (lam - 1), pow_succ]
    ring

theorem blockSyncTotal_le (d : ℕ) (μ lam : ℤ) :
    blockDagRec d (fun _ _ ↦ 1) (fun _ _ ↦ 1) μ lam ≤ (3 / 2 : ℝ) * (3 : ℝ) ^ d := by
  rw [blockSyncTotal, pow_succ]
  linarith

/-! ### Trade-Off Exponents $\alpha_{\min}$ and $\alpha_{\max}$ (`main.tex:488-506`) -/

/-- Optimal-work lower threshold $\alpha_{\min} = 1 / (3 - \log_2 3)$ (`main.tex:488`). -/
noncomputable def blockAlphaMin : ℝ :=
  1 / (3 - Real.logb 2 3)

lemma blockAlphaMin_eq : blockAlphaMin = 1 / (3 - Real.logb 2 3) := by
  rfl

/-- Communication-saturation upper threshold $\alpha_{\max} = 2 / (3 (2 - \log_2 3))$
(`main.tex:499`). -/
noncomputable def blockAlphaMax : ℝ :=
  2 / (3 * (2 - Real.logb 2 3))

lemma blockAlphaMax_eq : blockAlphaMax = 2 / (3 * (2 - Real.logb 2 3)) := by
  rfl

/-- Rigorous rational enclosure for $\log_2 3$: $19/12 < \log_2 3 < 65/41$
(proved from $2^{19} < 3^{12}$ and $3^{41} < 2^{65}$). -/
theorem logb_two_three_bounds :
    (19 : ℝ) / 12 < Real.logb 2 3 ∧ Real.logb 2 3 < 65 / 41 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog2]
    have hpow : ((2 : ℝ) ^ (19 : ℕ)) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · rw [div_lt_div_iff₀ hlog2 (by norm_num)]
    have hpow : ((3 : ℝ) ^ (41 : ℕ)) < (2 : ℝ) ^ (65 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

/-- Numeric enclosure for $\alpha_{\min}$ (`main.tex:488`): $0.70 < \alpha_{\min} < 0.71$. -/
theorem blockAlphaMin_bounds :
    (70 : ℝ) / 100 < blockAlphaMin ∧ blockAlphaMin < 71 / 100 := by
  obtain ⟨hlo, hhi⟩ := logb_two_three_bounds
  have hden : 0 < 3 - Real.logb 2 3 := by linarith
  unfold blockAlphaMin
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hden]; linarith
  · rw [div_lt_div_iff₀ hden (by norm_num)]; linarith

/-- Numeric enclosure for $\alpha_{\max}$ (`main.tex:499` prints $\approx 1.59$, whereas the exact
formula $2 / (3(2 - \log_2 3))$ satisfies $1.60 < \alpha_{\max} < 1.61$). -/
theorem blockAlphaMax_bounds :
    (160 : ℝ) / 100 < blockAlphaMax ∧ blockAlphaMax < 161 / 100 := by
  obtain ⟨hlo, hhi⟩ := logb_two_three_bounds
  have hden : 0 < 3 * (2 - Real.logb 2 3) := by linarith
  unfold blockAlphaMax
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hden]; linarith
  · rw [div_lt_div_iff₀ hden (by norm_num)]; linarith

lemma blockAlphaMin_lt_blockAlphaMax : blockAlphaMin < blockAlphaMax := by
  linarith [blockAlphaMin_bounds.2, blockAlphaMax_bounds.1]

/-! ### Leaf Sums and Full Truncated Trade-Off (`main.tex:445-506`) -/

private lemma three_rpow_eq_two_rpow_logb (x : ℝ) :
    (3 : ℝ) ^ x = ((2 : ℝ) ^ x) ^ Real.logb 2 3 := by
  have h3 : (3 : ℝ) = (2 : ℝ) ^ Real.logb 2 3 :=
    (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
  calc (3 : ℝ) ^ x = ((2 : ℝ) ^ Real.logb 2 3) ^ x := by rw [← h3]
    _ = (2 : ℝ) ^ (Real.logb 2 3 * x) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (x * Real.logb 2 3) := by rw [mul_comm]
    _ = ((2 : ℝ) ^ x) ^ Real.logb 2 3 := Real.rpow_mul (by norm_num) _ _

/-- Exact power-of-two leaf formulas (`main.tex:474-486`): when $2^{k_0} = p^\alpha$ and
$n_0 = n / 2^{k_0}$, we have $3^{k_0} = p^{\alpha \log_2 3}$,
$3^{k_0} n_0^3 = n^3 / p^{\alpha(3 - \log_2 3)}$, and
$3^{k_0} n_0^2 = n^2 / p^{\alpha(2 - \log_2 3)}$. -/
theorem blockLeaf_exact {n p α : ℝ} {k₀ : ℕ} (hp : 0 < p) (hk₀ : (2 : ℝ) ^ k₀ = p ^ α) :
    (3 : ℝ) ^ k₀ = p ^ (α * Real.logb 2 3) ∧
    (3 : ℝ) ^ k₀ * (n / (2 : ℝ) ^ k₀) ^ 3 = n ^ 3 / p ^ (α * (3 - Real.logb 2 3)) ∧
    (3 : ℝ) ^ k₀ * (n / (2 : ℝ) ^ k₀) ^ 2 = n ^ 2 / p ^ (α * (2 - Real.logb 2 3)) := by
  have h3k : (3 : ℝ) ^ k₀ = p ^ (α * Real.logb 2 3) := by
    rw [← Real.rpow_natCast (3 : ℝ) k₀, three_rpow_eq_two_rpow_logb,
      Real.rpow_natCast, hk₀, ← Real.rpow_mul hp.le]
  have hpa_pos : (0 : ℝ) < p ^ α := Real.rpow_pos_of_pos hp α
  have hpa_ne : p ^ α ≠ 0 := hpa_pos.ne'
  refine ⟨h3k, ?_, ?_⟩
  · rw [hk₀, h3k, div_pow, mul_div_left_comm]
    have hpow3 : (p ^ α) ^ (3 : ℕ) = p ^ (α * 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    have hdiv : p ^ (α * Real.logb 2 3) / p ^ (α * 3) = (p ^ (α * (3 - Real.logb 2 3)))⁻¹ := by
      rw [← Real.rpow_sub hp, ← Real.rpow_neg hp.le]
      congr 1; ring
    rw [hpow3, hdiv, div_eq_mul_inv]
  · rw [hk₀, h3k, div_pow, mul_div_left_comm]
    have hpow2 : (p ^ α) ^ (2 : ℕ) = p ^ (α * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    have hdiv : p ^ (α * Real.logb 2 3) / p ^ (α * 2) = (p ^ (α * (2 - Real.logb 2 3)))⁻¹ := by
      rw [← Real.rpow_sub hp, ← Real.rpow_neg hp.le]
      congr 1; ring
    rw [hpow2, hdiv, div_eq_mul_inv]

/-- Discrete-depth leaf bounds valid for arbitrary integer depth `k₀` satisfying
$p^\alpha \le 2^{k_0} \le 2 p^\alpha$ (for example $k_0 = \lceil \alpha \log_2 p \rceil$). -/
theorem blockLeaf_discrete_le {n p α : ℝ} {k₀ : ℕ}
    (hn : 0 ≤ n) (hp : 0 < p)
    (hlo : p ^ α ≤ (2 : ℝ) ^ k₀) (hhi : (2 : ℝ) ^ k₀ ≤ 2 * p ^ α) :
    (3 : ℝ) ^ k₀ ≤ 3 * p ^ (α * Real.logb 2 3) ∧
    (3 : ℝ) ^ k₀ * (n / (2 : ℝ) ^ k₀) ^ 3 ≤ 3 * (n ^ 3 / p ^ (α * (3 - Real.logb 2 3))) ∧
    (3 : ℝ) ^ k₀ * (n / (2 : ℝ) ^ k₀) ^ 2 ≤ 3 * (n ^ 2 / p ^ (α * (2 - Real.logb 2 3))) := by
  have hlog_pos : 0 < Real.logb 2 3 := by linarith [logb_two_three_bounds.1]
  have h3k : (3 : ℝ) ^ k₀ ≤ 3 * p ^ (α * Real.logb 2 3) := by
    have h2 : ((2 : ℝ) ^ k₀) ^ Real.logb 2 3 ≤ (2 * p ^ α) ^ Real.logb 2 3 :=
      Real.rpow_le_rpow (by positivity) hhi hlog_pos.le
    have h3 : (2 : ℝ) ^ Real.logb 2 3 = 3 :=
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
    calc (3 : ℝ) ^ k₀ = ((2 : ℝ) ^ k₀) ^ Real.logb 2 3 := by
            rw [← Real.rpow_natCast (3 : ℝ) k₀, three_rpow_eq_two_rpow_logb, Real.rpow_natCast]
      _ ≤ (2 * p ^ α) ^ Real.logb 2 3 := h2
      _ = (2 : ℝ) ^ Real.logb 2 3 * (p ^ α) ^ Real.logb 2 3 :=
            Real.mul_rpow (by norm_num) (by positivity)
      _ = 3 * p ^ (α * Real.logb 2 3) := by rw [h3, ← Real.rpow_mul hp.le]
  have hpa_pos : (0 : ℝ) < p ^ α := Real.rpow_pos_of_pos hp α
  have hdiv_le : n / (2 : ℝ) ^ k₀ ≤ n / p ^ α :=
    div_le_div_of_nonneg_left hn hpa_pos hlo
  refine ⟨h3k, ?_, ?_⟩
  · have hpow3 : (p ^ α) ^ (3 : ℕ) = p ^ (α * 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    have hdiv3 : p ^ (α * Real.logb 2 3) * (n / p ^ α) ^ 3 =
        n ^ 3 / p ^ (α * (3 - Real.logb 2 3)) := by
      rw [div_pow, hpow3, mul_div_left_comm, ← Real.rpow_sub hp]
      have hneg : α * Real.logb 2 3 - α * 3 = -(α * (3 - Real.logb 2 3)) := by ring
      rw [hneg, Real.rpow_neg hp.le, div_eq_mul_inv]
    calc (3 : ℝ) ^ k₀ * (n / (2 : ℝ) ^ k₀) ^ 3
        ≤ (3 * p ^ (α * Real.logb 2 3)) * (n / p ^ α) ^ 3 :=
          mul_le_mul h3k (pow_le_pow_left₀ (by positivity) hdiv_le 3)
            (by positivity) (by positivity)
      _ = 3 * (p ^ (α * Real.logb 2 3) * (n / p ^ α) ^ 3) := by ring
      _ = 3 * (n ^ 3 / p ^ (α * (3 - Real.logb 2 3))) := by rw [hdiv3]
  · have hpow2 : (p ^ α) ^ (2 : ℕ) = p ^ (α * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
    have hdiv2 : p ^ (α * Real.logb 2 3) * (n / p ^ α) ^ 2 =
        n ^ 2 / p ^ (α * (2 - Real.logb 2 3)) := by
      rw [div_pow, hpow2, mul_div_left_comm, ← Real.rpow_sub hp]
      have hneg : α * Real.logb 2 3 - α * 2 = -(α * (2 - Real.logb 2 3)) := by ring
      rw [hneg, Real.rpow_neg hp.le, div_eq_mul_inv]
    calc (3 : ℝ) ^ k₀ * (n / (2 : ℝ) ^ k₀) ^ 2
        ≤ (3 * p ^ (α * Real.logb 2 3)) * (n / p ^ α) ^ 2 :=
          mul_le_mul h3k (pow_le_pow_left₀ (by positivity) hdiv_le 2)
            (by positivity) (by positivity)
      _ = 3 * (p ^ (α * Real.logb 2 3) * (n / p ^ α) ^ 2) := by ring
      _ = 3 * (n ^ 2 / p ^ (α * (2 - Real.logb 2 3))) := by rw [hdiv2]

/-- **Section 4.2 Trade-Off Theorem** (`main.tex:488-506`): for $n = 2^\mu$, $p = 2^\lambda \ge 1$,
and truncation depth $k_0$ with $p^\alpha \le 2^{k_0} \le 2 p^\alpha$:
- for $\alpha \ge \alpha_{\min}$, total computation work satisfies $W \le 5 n^3 / p$;
- for $\alpha \ge \alpha_{\max}$, total communication satisfies $H \le 13 n^2 / p^{2/3}$;
- for $0 \le \alpha \le \alpha_{\max}$, total communication satisfies
  $H \le 13 n^2 / p^{\alpha (2 - \log_2 3)}$;
- total synchronization satisfies $S \le \frac{9}{2} p^{\alpha \log_2 3}$. -/
theorem blockRecursive_cost_tradeoff {μ lam : ℤ} {k₀ : ℕ} {α : ℝ}
    (hlam : 0 ≤ lam)
    (hlo : ((2 : ℝ) ^ lam) ^ α ≤ (2 : ℝ) ^ k₀)
    (hhi : (2 : ℝ) ^ k₀ ≤ 2 * ((2 : ℝ) ^ lam) ^ α) :
    let n : ℝ := (2 : ℝ) ^ μ
    let p : ℝ := (2 : ℝ) ^ lam
    let W := blockDagRec k₀
      (fun a b ↦ (2 : ℝ) ^ (3 * a - b))
      (fun a _ ↦ ((2 : ℝ) ^ a) ^ 3) μ lam
    let H := blockDagRec k₀
      (fun a b ↦ (2 : ℝ) ^ (2 * (a : ℝ) - (2 / 3 : ℝ) * (b : ℝ)))
      (fun a _ ↦ ((2 : ℝ) ^ a) ^ 2) μ lam
    let S := blockDagRec k₀ (fun _ _ ↦ 1) (fun _ _ ↦ 1) μ lam
    (blockAlphaMin ≤ α → W ≤ 5 * (n ^ 3 / p)) ∧
    (blockAlphaMax ≤ α → H ≤ 13 * (n ^ 2 / p ^ ((2 : ℝ) / 3))) ∧
    (α ≤ blockAlphaMax → H ≤ 13 * (n ^ 2 / p ^ (α * (2 - Real.logb 2 3)))) ∧
    S ≤ (9 / 2 : ℝ) * p ^ (α * Real.logb 2 3) := by
  intro n p W H S
  have hn_pos : 0 < n := by positivity
  have hp_ge1 : 1 ≤ p := one_le_zpow₀ (by norm_num) hlam
  have hp_pos : 0 < p := by linarith
  have h2_div : (2 : ℝ) ^ (μ - (k₀ : ℤ)) = n / (2 : ℝ) ^ k₀ := by
    simp only [n, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  have hleaf := blockLeaf_discrete_le hn_pos.le hp_pos hlo hhi
  have hW_eq : W =
      (∑ i ∈ Finset.range k₀, ∑ j ∈ Finset.range (i + 1),
        (blockDagPaths i j : ℝ) * (2 : ℝ) ^ (3 * (μ - i) - (lam - ((i - j : ℕ) : ℤ)))) +
      (3 : ℝ) ^ k₀ * (n / (2 : ℝ) ^ k₀) ^ 3 := by
    rw [show W = _ from blockDagRec_eq_sum k₀ _ _ μ lam]
    congr 1
    rw [← Finset.sum_mul, blockDagPaths_sum, h2_div]
  have hH_eq : H =
      (∑ i ∈ Finset.range k₀, ∑ j ∈ Finset.range (i + 1),
        (blockDagPaths i j : ℝ) *
          (2 : ℝ) ^ (2 * ((μ - i : ℤ) : ℝ) - (2 / 3 : ℝ) * ((lam - ((i - j : ℕ) : ℤ) : ℤ) : ℝ))) +
      (3 : ℝ) ^ k₀ * (n / (2 : ℝ) ^ k₀) ^ 2 := by
    rw [show H = _ from blockDagRec_eq_sum k₀ _ _ μ lam]
    congr 1
    rw [← Finset.sum_mul, blockDagPaths_sum, h2_div]
  have hW_base : (2 : ℝ) ^ (3 * μ - lam) = n ^ 3 / p := by
    simp only [n, p, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [← zpow_natCast ((2 : ℝ) ^ μ) 3, ← zpow_mul, mul_comm]
    rfl
  have hH_base : (2 : ℝ) ^ (2 * (μ : ℝ) - (2 / 3 : ℝ) * (lam : ℝ)) = n ^ 2 / p ^ ((2 : ℝ) / 3) := by
    simp only [n, p]
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1
    · rw [← Real.rpow_intCast (2 : ℝ) μ, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]; norm_num
    · rw [← Real.rpow_intCast (2 : ℝ) lam,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hW_in : W ≤ 2 * (n ^ 3 / p) + 3 * (n ^ 3 / p ^ (α * (3 - Real.logb 2 3))) := by
    rw [hW_eq]
    have h1 := blockWorkInnerSum_le μ lam k₀
    rw [hW_base] at h1
    linarith [hleaf.2.1]
  have hH_in :
      H ≤ 10 * (n ^ 2 / p ^ ((2 : ℝ) / 3)) + 3 * (n ^ 2 / p ^ (α * (2 - Real.logb 2 3))) := by
    rw [hH_eq]
    have h1 := blockCommInnerSum_le μ lam k₀
    rw [hH_base] at h1
    linarith [hleaf.2.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hα
    have h3l : 0 < 3 - Real.logb 2 3 := by linarith [logb_two_three_bounds.2]
    have hexp : 1 ≤ α * (3 - Real.logb 2 3) := by
      have := mul_le_mul_of_nonneg_right hα h3l.le
      unfold blockAlphaMin at this
      rwa [one_div_mul_cancel h3l.ne'] at this
    have hp_le : p ≤ p ^ (α * (3 - Real.logb 2 3)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp
    have hdiv : n ^ 3 / p ^ (α * (3 - Real.logb 2 3)) ≤ n ^ 3 / p :=
      div_le_div_of_nonneg_left (by positivity) hp_pos hp_le
    linarith
  · intro hα
    have h2l : 0 < 2 - Real.logb 2 3 := by linarith [logb_two_three_bounds.2]
    have hexp : (2 : ℝ) / 3 ≤ α * (2 - Real.logb 2 3) := by
      have := mul_le_mul_of_nonneg_right hα h2l.le
      unfold blockAlphaMax at this
      have hsimp : 2 / (3 * (2 - Real.logb 2 3)) * (2 - Real.logb 2 3) = 2 / 3 := by
        field_simp [h2l.ne']
      linarith
    have hp_le : p ^ ((2 : ℝ) / 3) ≤ p ^ (α * (2 - Real.logb 2 3)) :=
      Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp
    have hdiv : n ^ 2 / p ^ (α * (2 - Real.logb 2 3)) ≤ n ^ 2 / p ^ ((2 : ℝ) / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hp_le
    linarith
  · intro hα
    have h2l : 0 < 2 - Real.logb 2 3 := by linarith [logb_two_three_bounds.2]
    have hexp : α * (2 - Real.logb 2 3) ≤ (2 : ℝ) / 3 := by
      have := mul_le_mul_of_nonneg_right hα h2l.le
      unfold blockAlphaMax at this
      have hsimp : 2 / (3 * (2 - Real.logb 2 3)) * (2 - Real.logb 2 3) = 2 / 3 := by
        field_simp [h2l.ne']
      linarith
    have hp_le : p ^ (α * (2 - Real.logb 2 3)) ≤ p ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp
    have hdiv : n ^ 2 / p ^ ((2 : ℝ) / 3) ≤ n ^ 2 / p ^ (α * (2 - Real.logb 2 3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hp_le
    linarith
  · have hS := blockSyncTotal_le k₀ μ lam
    linarith [hleaf.1]

/-- Asymptotic `IsBigO` summary of Section 4.2 (`main.tex:493-506`) in the trade-off regime
$\alpha_{\min} \le \alpha \le \alpha_{\max}$. -/
theorem blockRecursive_cost_isBigO_mid (α : ℝ)
    (hα_lo : blockAlphaMin ≤ α) (hα_hi : α ≤ blockAlphaMax) :
    let D := { x : ℤ × ℤ × ℕ //
      0 ≤ x.2.1 ∧ ((2 : ℝ) ^ x.2.1) ^ α ≤ (2 : ℝ) ^ x.2.2 ∧
      (2 : ℝ) ^ x.2.2 ≤ 2 * ((2 : ℝ) ^ x.2.1) ^ α }
    ((fun x : D ↦ blockDagRec x.1.2.2
        (fun a b ↦ (2 : ℝ) ^ (3 * a - b)) (fun a _ ↦ ((2 : ℝ) ^ a) ^ 3) x.1.1 x.1.2.1) =O[⊤]
      (fun x : D ↦ ((2 : ℝ) ^ x.1.1) ^ 3 / (2 : ℝ) ^ x.1.2.1)) ∧
    ((fun x : D ↦ blockDagRec x.1.2.2
        (fun a b ↦ (2 : ℝ) ^ (2 * (a : ℝ) - (2 / 3 : ℝ) * (b : ℝ)))
        (fun a _ ↦ ((2 : ℝ) ^ a) ^ 2) x.1.1 x.1.2.1) =O[⊤]
      (fun x : D ↦ ((2 : ℝ) ^ x.1.1) ^ 2 /
        ((2 : ℝ) ^ x.1.2.1) ^ (α * (2 - Real.logb 2 3)))) ∧
    ((fun x : D ↦ blockDagRec x.1.2.2 (fun _ _ ↦ 1) (fun _ _ ↦ 1) x.1.1 x.1.2.1) =O[⊤]
      (fun x : D ↦ ((2 : ℝ) ^ x.1.2.1) ^ (α * Real.logb 2 3))) := by
  intro D
  have hnonneg : ∀ (d : ℕ) (f g : ℤ → ℤ → ℝ) (μ lam : ℤ),
      (∀ a b, 0 ≤ f a b) → (∀ a b, 0 ≤ g a b) → 0 ≤ blockDagRec d f g μ lam := by
    intro d f g μ lam hf hg
    induction d generalizing μ lam with
    | zero => exact hg μ lam
    | succ d ih =>
      simp only [blockDagRec_succ]
      linarith [ih (μ - 1) lam, ih (μ - 1) (lam - 1), hf μ lam]
  refine ⟨?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 5 (Filter.eventually_top.2 fun x ↦ ?_)
    have hnn : 0 ≤ blockDagRec x.1.2.2 (fun a b ↦ (2 : ℝ) ^ (3 * a - b))
        (fun a _ ↦ ((2 : ℝ) ^ a) ^ 3) x.1.1 x.1.2.1 :=
      hnonneg _ _ _ _ _ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (blockRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2).1 hα_lo
  · refine Asymptotics.IsBigO.of_bound 13 (Filter.eventually_top.2 fun x ↦ ?_)
    have hnn : 0 ≤ blockDagRec x.1.2.2
        (fun a b ↦ (2 : ℝ) ^ (2 * (a : ℝ) - (2 / 3 : ℝ) * (b : ℝ)))
        (fun a _ ↦ ((2 : ℝ) ^ a) ^ 2) x.1.1 x.1.2.1 :=
      hnonneg _ _ _ _ _ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (blockRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2).2.2.1 hα_hi
  · refine Asymptotics.IsBigO.of_bound (9 / 2) (Filter.eventually_top.2 fun x ↦ ?_)
    have hnn : 0 ≤ blockDagRec x.1.2.2 (fun _ _ ↦ 1) (fun _ _ ↦ 1) x.1.1 x.1.2.1 :=
      hnonneg _ _ _ _ _ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (blockRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2).2.2.2

/-- Asymptotic `IsBigO` summary of Section 4.2 (`main.tex:493-506`) in the communication-optimal
regime $\alpha \ge \alpha_{\max}$. -/
theorem blockRecursive_cost_isBigO_high (α : ℝ) (hα_hi : blockAlphaMax ≤ α) :
    let D := { x : ℤ × ℤ × ℕ //
      0 ≤ x.2.1 ∧ ((2 : ℝ) ^ x.2.1) ^ α ≤ (2 : ℝ) ^ x.2.2 ∧
      (2 : ℝ) ^ x.2.2 ≤ 2 * ((2 : ℝ) ^ x.2.1) ^ α }
    ((fun x : D ↦ blockDagRec x.1.2.2
        (fun a b ↦ (2 : ℝ) ^ (3 * a - b)) (fun a _ ↦ ((2 : ℝ) ^ a) ^ 3) x.1.1 x.1.2.1) =O[⊤]
      (fun x : D ↦ ((2 : ℝ) ^ x.1.1) ^ 3 / (2 : ℝ) ^ x.1.2.1)) ∧
    ((fun x : D ↦ blockDagRec x.1.2.2
        (fun a b ↦ (2 : ℝ) ^ (2 * (a : ℝ) - (2 / 3 : ℝ) * (b : ℝ)))
        (fun a _ ↦ ((2 : ℝ) ^ a) ^ 2) x.1.1 x.1.2.1) =O[⊤]
      (fun x : D ↦ ((2 : ℝ) ^ x.1.1) ^ 2 / ((2 : ℝ) ^ x.1.2.1) ^ ((2 : ℝ) / 3))) ∧
    ((fun x : D ↦ blockDagRec x.1.2.2 (fun _ _ ↦ 1) (fun _ _ ↦ 1) x.1.1 x.1.2.1) =O[⊤]
      (fun x : D ↦ ((2 : ℝ) ^ x.1.2.1) ^ (α * Real.logb 2 3))) := by
  intro D
  have hα_lo : blockAlphaMin ≤ α := blockAlphaMin_lt_blockAlphaMax.le.trans hα_hi
  have hnonneg : ∀ (d : ℕ) (f g : ℤ → ℤ → ℝ) (μ lam : ℤ),
      (∀ a b, 0 ≤ f a b) → (∀ a b, 0 ≤ g a b) → 0 ≤ blockDagRec d f g μ lam := by
    intro d f g μ lam hf hg
    induction d generalizing μ lam with
    | zero => exact hg μ lam
    | succ d ih =>
      simp only [blockDagRec_succ]
      linarith [ih (μ - 1) lam, ih (μ - 1) (lam - 1), hf μ lam]
  refine ⟨?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 5 (Filter.eventually_top.2 fun x ↦ ?_)
    have hnn : 0 ≤ blockDagRec x.1.2.2 (fun a b ↦ (2 : ℝ) ^ (3 * a - b))
        (fun a _ ↦ ((2 : ℝ) ^ a) ^ 3) x.1.1 x.1.2.1 :=
      hnonneg _ _ _ _ _ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (blockRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2).1 hα_lo
  · refine Asymptotics.IsBigO.of_bound 13 (Filter.eventually_top.2 fun x ↦ ?_)
    have hnn : 0 ≤ blockDagRec x.1.2.2
        (fun a b ↦ (2 : ℝ) ^ (2 * (a : ℝ) - (2 / 3 : ℝ) * (b : ℝ)))
        (fun a _ ↦ ((2 : ℝ) ^ a) ^ 2) x.1.1 x.1.2.1 :=
      hnonneg _ _ _ _ _ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (blockRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2).2.1 hα_hi
  · refine Asymptotics.IsBigO.of_bound (9 / 2) (Filter.eventually_top.2 fun x ↦ ?_)
    have hnn : 0 ≤ blockDagRec x.1.2.2 (fun _ _ ↦ 1) (fun _ _ ↦ 1) x.1.1 x.1.2.1 :=
      hnonneg _ _ _ _ _ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
    exact (blockRecursive_cost_tradeoff x.2.1 x.2.2.1 x.2.2.2).2.2.2

/-! ### Recursive `BSPSchedule` Realization (`main.tex:295-307`) -/

/-- Reindex a `BSPSchedule` across a processor-count equality `p = q`. -/
@[expose] def BSPSchedule.castProc {p q : ℕ} (h : p = q) (s : BSPSchedule p) : BSPSchedule q where
  supersteps := s.supersteps
  compCost := fun k r ↦ s.compCost k (r.cast h.symm)
  commCost := fun k r ↦ s.commCost k (r.cast h.symm)
  compCost_nonneg := fun k r ↦ s.compCost_nonneg k (r.cast h.symm)
  commCost_nonneg := fun k r ↦ s.commCost_nonneg k (r.cast h.symm)

lemma BSPSchedule.supersteps_castProc {p q : ℕ} (h : p = q) (s : BSPSchedule p) :
    (s.castProc h).supersteps = s.supersteps :=
  rfl

lemma BSPSchedule.totalWork_castProc {p q : ℕ} (h : p = q) (hp : 0 < p) (s : BSPSchedule p) :
    (s.castProc h).totalWork (h ▸ hp) = s.totalWork hp := by
  subst h
  rfl

lemma BSPSchedule.totalComm_castProc {p q : ℕ} (h : p = q) (hp : 0 < p) (s : BSPSchedule p) :
    (s.castProc h).totalComm (h ▸ hp) = s.totalComm hp := by
  subst h
  rfl

/-- Explicit recursive `BSPSchedule` implementing the Section 4.1–4.2 parallel block-recursive
control flow on $p = 2^\ell$ processors down to recursion depth $d \le \ell$ (`main.tex:301`):
Step 1 runs on all $q$ processors, Step 3 splits into two equal $q/2$-processor sub-schedules via
`BSPSchedule.parSplit`, Step 5 runs on all $q$ processors, and dense matrix-multiplication
updates incur $c_W \cdot 2^{3\mu - \ell}$ work, $c_H \cdot 2^{2\mu - 2\ell/3}$ communication, and
$1$ superstep per level (and $c_W (2^\mu)^3, c_H (2^\mu)^2, 1$ at leaves). -/
@[expose] noncomputable def blockRecursiveBSPSchedule (cW cH : ℝ) (hcW : 0 ≤ cW) (hcH : 0 ≤ cH) :
    (d : ℕ) → (μ : ℤ) → (ℓ : ℕ) → d ≤ ℓ → BSPSchedule (2 ^ ℓ)
  | 0, μ, ℓ, _ =>
      BSPSchedule.single (2 ^ ℓ)
        (fun _ ↦ cW * ((2 : ℝ) ^ μ) ^ 3)
        (fun _ ↦ cH * ((2 : ℝ) ^ μ) ^ 2)
        (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)
  | d + 1, μ, ℓ + 1, hle =>
      let s1 := blockRecursiveBSPSchedule cW cH hcW hcH d (μ - 1) (ℓ + 1) (by omega)
      let smid_half := blockRecursiveBSPSchedule cW cH hcW hcH d (μ - 1) ℓ (by omega)
      let smid := (smid_half.parSplit smid_half).castProc (by ring : 2 ^ ℓ + 2 ^ ℓ = 2 ^ (ℓ + 1))
      let supd := BSPSchedule.single (2 ^ (ℓ + 1))
        (fun _ ↦ cW * (2 : ℝ) ^ (3 * μ - ((ℓ + 1 : ℕ) : ℤ)))
        (fun _ ↦ cH * (2 : ℝ) ^ (2 * (μ : ℝ) - (2 / 3 : ℝ) * ((ℓ + 1 : ℕ) : ℝ)))
        (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)
      ((s1.append smid).append s1).append supd
  | _ + 1, _, 0, hle => (Nat.not_succ_le_zero _ hle).elim

private lemma totalWork_single_const {p : ℕ} (hp : 0 < p) (w h : ℝ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (BSPSchedule.single p (fun _ ↦ w) (fun _ ↦ h) (fun _ ↦ hw) (fun _ ↦ hh)).totalWork hp = w := by
  let s := BSPSchedule.single p (fun _ ↦ w) (fun _ ↦ h) (fun _ ↦ hw) (fun _ ↦ hh)
  have hsum : s.totalWork hp = s.stepWork hp ⟨0, Nat.zero_lt_one⟩ :=
    (BSPSchedule.totalWork_eq_sum hp s).trans
      (Fin.sum_univ_one (f := fun k : Fin 1 ↦ s.stepWork hp k))
  rw [hsum]
  exact le_antisymm
    (BSPSchedule.stepWork_le hp s ⟨0, Nat.zero_lt_one⟩ fun _ ↦ le_rfl)
    (BSPSchedule.le_stepWork hp s ⟨0, Nat.zero_lt_one⟩ ⟨0, hp⟩)

private lemma totalComm_single_const {p : ℕ} (hp : 0 < p) (w h : ℝ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (BSPSchedule.single p (fun _ ↦ w) (fun _ ↦ h) (fun _ ↦ hw) (fun _ ↦ hh)).totalComm hp = h := by
  let s := BSPSchedule.single p (fun _ ↦ w) (fun _ ↦ h) (fun _ ↦ hw) (fun _ ↦ hh)
  have hsum : s.totalComm hp = s.stepComm hp ⟨0, Nat.zero_lt_one⟩ :=
    (BSPSchedule.totalComm_eq_sum hp s).trans
      (Fin.sum_univ_one (f := fun k : Fin 1 ↦ s.stepComm hp k))
  rw [hsum]
  exact le_antisymm
    (BSPSchedule.stepComm_le hp s ⟨0, Nat.zero_lt_one⟩ fun _ ↦ le_rfl)
    (BSPSchedule.le_stepComm hp s ⟨0, Nat.zero_lt_one⟩ ⟨0, hp⟩)

/-- The recursive `BSPSchedule`'s total computation work is bounded by `cW` times the Section 4.2
DAG recurrence `blockDagRec`. -/
theorem blockRecursiveBSPSchedule_totalWork_le (cW cH : ℝ) (hcW : 0 ≤ cW) (hcH : 0 ≤ cH)
    (d : ℕ) (μ : ℤ) (ℓ : ℕ) (hle : d ≤ ℓ) :
    (blockRecursiveBSPSchedule cW cH hcW hcH d μ ℓ hle).totalWork (pow_pos Nat.zero_lt_two ℓ) ≤
      cW * blockDagRec d (fun a b ↦ (2 : ℝ) ^ (3 * a - b))
        (fun a _ ↦ ((2 : ℝ) ^ a) ^ 3) μ (ℓ : ℤ) := by
  induction d generalizing μ ℓ with
  | zero =>
    rw [blockDagRec_zero]
    simp only [blockRecursiveBSPSchedule]
    rw [totalWork_single_const]
  | succ d ih =>
    cases ℓ with
    | zero => exact (Nat.not_succ_le_zero _ hle).elim
    | succ ℓ =>
      simp only [blockRecursiveBSPSchedule]
      rw [BSPSchedule.totalWork_append, BSPSchedule.totalWork_append, BSPSchedule.totalWork_append]
      rw [BSPSchedule.totalWork_castProc (by ring : 2 ^ ℓ + 2 ^ ℓ = 2 ^ (ℓ + 1))
        (Nat.add_pos_left (pow_pos Nat.zero_lt_two ℓ) _)]
      rw [totalWork_single_const]
      have h1 := ih (μ - 1) (ℓ + 1) (by omega)
      have h2 := ih (μ - 1) ℓ (by omega)
      have hpar := BSPSchedule.totalWork_parSplit_self (pow_pos Nat.zero_lt_two ℓ)
        (blockRecursiveBSPSchedule cW cH hcW hcH d (μ - 1) ℓ (by omega))
      rw [blockDagRec_succ]
      have hsub : ((ℓ + 1 : ℕ) : ℤ) - 1 = (ℓ : ℤ) := by push_cast; ring
      rw [hsub]
      linarith

/-- The recursive `BSPSchedule`'s total communication cost is bounded by `cH` times the Section 4.2
DAG recurrence `blockDagRec`. -/
theorem blockRecursiveBSPSchedule_totalComm_le (cW cH : ℝ) (hcW : 0 ≤ cW) (hcH : 0 ≤ cH)
    (d : ℕ) (μ : ℤ) (ℓ : ℕ) (hle : d ≤ ℓ) :
    (blockRecursiveBSPSchedule cW cH hcW hcH d μ ℓ hle).totalComm (pow_pos Nat.zero_lt_two ℓ) ≤
      cH * blockDagRec d (fun a b ↦ (2 : ℝ) ^ (2 * (a : ℝ) - (2 / 3 : ℝ) * (b : ℝ)))
        (fun a _ ↦ ((2 : ℝ) ^ a) ^ 2) μ (ℓ : ℤ) := by
  induction d generalizing μ ℓ with
  | zero =>
    rw [blockDagRec_zero]
    simp only [blockRecursiveBSPSchedule]
    rw [totalComm_single_const]
  | succ d ih =>
    cases ℓ with
    | zero => exact (Nat.not_succ_le_zero _ hle).elim
    | succ ℓ =>
      simp only [blockRecursiveBSPSchedule]
      rw [BSPSchedule.totalComm_append, BSPSchedule.totalComm_append, BSPSchedule.totalComm_append]
      rw [BSPSchedule.totalComm_castProc (by ring : 2 ^ ℓ + 2 ^ ℓ = 2 ^ (ℓ + 1))
        (Nat.add_pos_left (pow_pos Nat.zero_lt_two ℓ) _)]
      rw [totalComm_single_const]
      have h1 := ih (μ - 1) (ℓ + 1) (by omega)
      have h2 := ih (μ - 1) ℓ (by omega)
      have hpar := BSPSchedule.totalComm_parSplit_self (pow_pos Nat.zero_lt_two ℓ)
        (blockRecursiveBSPSchedule cW cH hcW hcH d (μ - 1) ℓ (by omega))
      rw [blockDagRec_succ]
      have hsub : ((ℓ + 1 : ℕ) : ℤ) - 1 = (ℓ : ℤ) := by push_cast; ring
      have hcast : (((ℓ + 1 : ℕ) : ℤ) : ℝ) = ((ℓ + 1 : ℕ) : ℝ) := by norm_cast
      rw [hsub, hcast]
      linarith

/-- The recursive `BSPSchedule`'s superstep count equals `blockDagRec d 1 1 = (3^(d+1) - 1) / 2`
(`main.tex:433, 468, 503`). -/
theorem blockRecursiveBSPSchedule_supersteps_eq (cW cH : ℝ) (hcW : 0 ≤ cW) (hcH : 0 ≤ cH)
    (d : ℕ) (μ : ℤ) (ℓ : ℕ) (hle : d ≤ ℓ) :
    ((blockRecursiveBSPSchedule cW cH hcW hcH d μ ℓ hle).supersteps : ℝ) =
      blockDagRec d (fun _ _ ↦ 1) (fun _ _ ↦ 1) μ (ℓ : ℤ) := by
  induction d generalizing μ ℓ with
  | zero =>
    simp [blockRecursiveBSPSchedule, BSPSchedule.supersteps_single, blockDagRec_zero]
  | succ d ih =>
    cases ℓ with
    | zero => exact (Nat.not_succ_le_zero _ hle).elim
    | succ ℓ =>
      simp only [blockRecursiveBSPSchedule, BSPSchedule.supersteps_append,
        BSPSchedule.supersteps_castProc, BSPSchedule.supersteps_parSplit, max_self,
        BSPSchedule.supersteps_single]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rw [ih (μ - 1) (ℓ + 1) (by omega), ih (μ - 1) ℓ (by omega), blockDagRec_succ]
      have hsub : ((ℓ + 1 : ℕ) : ℤ) - 1 = (ℓ : ℤ) := by push_cast; ring
      rw [hsub]
      ring

/-- Non-degenerate witness verifying `blockRecursive_cost_tradeoff` and
`blockRecursiveBSPSchedule` on concrete parameters ($n = 2^{12}$, $p = 2^6$, $d = 6$,
$\alpha = 1$). -/
theorem witness_blockCost_nondegenerate :
    let sched := blockRecursiveBSPSchedule 4 5 (by norm_num) (by norm_num) 6 12 6 le_rfl
    sched.supersteps = 1093 ∧
    sched.totalWork (pow_pos Nat.zero_lt_two 6) ≤
      20 * (((2 : ℝ) ^ (12 : ℤ)) ^ 3 / (2 : ℝ) ^ (6 : ℤ)) ∧
    blockAlphaMin < 1 ∧ (1 : ℝ) < blockAlphaMax := by
  intro sched
  have hS : (sched.supersteps : ℝ) = ((3 : ℝ) ^ 7 - 1) / 2 := by
    rw [blockRecursiveBSPSchedule_supersteps_eq, blockSyncTotal]
  have hS_nat : sched.supersteps = 1093 := by
    have hval : ((3 : ℝ) ^ 7 - 1) / 2 = 1093 := by norm_num
    have : (sched.supersteps : ℝ) = (1093 : ℝ) := by linarith
    exact_mod_cast this
  have hlo : ((2 : ℝ) ^ (6 : ℤ)) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num
  have hhi : (2 : ℝ) ^ (6 : ℕ) ≤ 2 * ((2 : ℝ) ^ (6 : ℤ)) ^ (1 : ℝ) := by norm_num
  have hα_lo : blockAlphaMin ≤ 1 := by linarith [blockAlphaMin_bounds.2]
  have hW1 : sched.totalWork (pow_pos Nat.zero_lt_two 6) ≤
      4 * blockDagRec 6 (fun a b ↦ (2 : ℝ) ^ (3 * a - b))
        (fun a _ ↦ ((2 : ℝ) ^ a) ^ 3) 12 6 :=
    blockRecursiveBSPSchedule_totalWork_le 4 5 (by norm_num) (by norm_num) 6 12 6 le_rfl
  have hW2 := (blockRecursive_cost_tradeoff (μ := 12) (lam := 6) (k₀ := 6) (α := 1)
    (by norm_num) hlo hhi).1 hα_lo
  refine ⟨hS_nat, ?_, ?_, ?_⟩
  · linarith
  · linarith [blockAlphaMin_bounds.2]
  · linarith [blockAlphaMax_bounds.1]

end Papers.arxiv_2608_07724
