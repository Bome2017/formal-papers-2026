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
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2608_19538.ChungLu

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Law Sequences, Core Definitions, Dyadic Moment Bounds, and Canonical Witness Family

This module formalizes Definitions 2.1 and 2.2 (`\label{defn:powerlaw}`, `main.tex`,
lines 514–518 and 536–542), the core threshold $t = n^\gamma$ with $\gamma = 1/\log\log n$
and core vertex set $S_C$ (lines 558–566, 647–665), dyadic volume/moment bounds for
power-law expected-degree sequences, asymptotic growth lemmas for $n^{\alpha/\log\log n}$,
and an explicit unconditional canonical power-law sequence family `canonicalPowerLawFamily`
inhabiting all standing hypotheses for every $\beta \in [2, 3)$.

## Main definitions

- `Papers.arxiv_2608_19538.degreeCount`, `IsPowerLawGraph`: Graph-level power-law degree
  distribution (Definition 2.1, `main.tex`, lines 514–518).
- `Papers.arxiv_2608_19538.coreGamma`, `coreThreshold`, `weightCore`, `degreeCore`,
  `degreeCoreClassical`, `coreNeighbors`, `nonCoreNeighbors`: Core parameters and partitions.
- `Papers.arxiv_2608_19538.PowerLawSequenceFamily`: Chung–Lu power-law expected-degree
  sequence family with exponent $\beta$ (Definition 2.2, `main.tex`, lines 520–542).
- `Papers.arxiv_2608_19538.canonicalPowerLawWeights`, `canonicalPowerLawFamily`:
  Concrete Chung–Lu power-law family with exact tail count $\lfloor n x^{1-\beta}\rfloor$
  on $[1, \sqrt{n}]$ for all $\beta \in [2, 3)$.

## Main results

- `Papers.arxiv_2608_19538.PowerLawSequenceFamily.totalWeight_le_mul_linear` and
  `totalWeight_le_mul_log`: $W = O(n)$ for $\beta > 2$ and $W = O(n \log n)$ for $\beta \ge 2$.
- `Papers.arxiv_2608_19538.PowerLawSequenceFamily.volumePow_two_lt_le`:
  $\sum_{w_v < T} w_v^2 = O(n T^{3-\beta})$ for all $\beta \in [2, 3)$.
- `Papers.arxiv_2608_19538.log_log_pos`, `tendsto_log_log_nat`, and
  `tendsto_rpow_coreGamma_div_log_pow`: positivity and divergence of $\log\log n$ and
  $n^{\alpha / \log\log n} / (\log n)^k \to \infty$ for all $\alpha > 0$ and $k \in \mathbb{N}$.
- `Papers.arxiv_2608_19538.canonicalPowerLaw_nonvacuity`: Unconditional non-vacuity of
  `PowerLawSequenceFamily β` for every $\beta \in [2, 3)$.
-/

public section

open Filter Real
open scoped BigOperators Topology

namespace Papers.arxiv_2608_19538

section Definitions

variable {V : Type*} [Fintype V]

/-- Number of vertices of exact degree `k` in `G`, $N_k = |\{v \in V : \deg(v) = k\}|$
(`main.tex`, lines 517, 621–623). -/
def degreeCount (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : V ↦ G.degree v = k).card

/-- **Definition 2.1** (`\label{defn:powerlaw}`, `main.tex`, lines 514–518): graph-level
power-law degree distribution $N_k = \Theta(n k^{-\beta})$ on $1 \le k \le \Delta$. -/
def IsPowerLawGraph (β cLower cUpper : ℝ) (Δ : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Δ →
    cLower * (Fintype.card V : ℝ) * (k : ℝ) ^ (-β) ≤ (degreeCount G k : ℝ) ∧
    (degreeCount G k : ℝ) ≤ cUpper * (Fintype.card V : ℝ) * (k : ℝ) ^ (-β)

/-- Core threshold exponent $\gamma(n) = 1 / \log \log n$ (`main.tex`, lines 560, 648–649). -/
noncomputable def coreGamma (n : ℕ) : ℝ := 1 / Real.log (Real.log (n : ℝ))

/-- Core weight/degree threshold $t(n) = n^{\gamma(n)}$ (`main.tex`, lines 562, 653). -/
noncomputable def coreThreshold (n : ℕ) : ℝ := (n : ℝ) ^ coreGamma n

/-- Upper weight tail set $\{v \in V : w_v \ge x\}$ (`main.tex`, line 540). -/
noncomputable def weightTailFinset (W : ChungLuWeights V) (x : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ x ≤ W.weight v

/-- Expected-degree core $S_C = \{v \in V : w_v \ge t(n)\}$ (`main.tex`, line 564). -/
noncomputable def weightCore (W : ChungLuWeights V) : Finset V :=
  weightTailFinset W (coreThreshold (Fintype.card V))

/-- Realized-degree core $S_C = \{v \in V : \deg_G(v) \ge n^\gamma\}$
(`main.tex`, lines 651–653, 700). -/
noncomputable def degreeCore (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ coreThreshold (Fintype.card V) ≤ (G.degree v : ℝ)

/-- Classical realized-degree core requiring no `[DecidableRel G.Adj]` instance. -/
noncomputable def degreeCoreClassical (G : SimpleGraph V) : Finset V := by
  classical
  exact degreeCore G

/-- Neighbors of `u` belonging to a core set `S`: $S_{\mathrm{in}}(u) = \delta(u) \cap S$
(`main.tex`, lines 659–661, 779). -/
def coreNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (S : Finset V) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun v ↦ v ∈ S

/-- Neighbors of `u` outside a core set `S`: $S_{\mathrm{out}}(u) = \delta(u) \setminus S$
(`main.tex`, lines 663–665, 779). -/
def nonCoreNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (S : Finset V) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun v ↦ v ∉ S

/-- Formula for `coreGamma n`. -/
theorem coreGamma_eq (n : ℕ) : coreGamma n = 1 / Real.log (Real.log (n : ℝ)) := by
  simp only [coreGamma]

/-- Formula for `coreThreshold n`. -/
theorem coreThreshold_eq (n : ℕ) : coreThreshold n = (n : ℝ) ^ coreGamma n := by
  simp only [coreThreshold]

/-- Formula for `weightCore W`. -/
theorem weightCore_eq (W : ChungLuWeights V) :
    weightCore W = weightTailFinset W (coreThreshold (Fintype.card V)) := by
  simp only [weightCore]

/-- Membership characterization for `coreNeighbors`. -/
theorem mem_coreNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (S : Finset V) (u v : V) :
    v ∈ coreNeighbors G S u ↔ G.Adj u v ∧ v ∈ S := by
  simp [coreNeighbors, SimpleGraph.mem_neighborFinset]

/-- Membership characterization for `nonCoreNeighbors`. -/
theorem mem_nonCoreNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (S : Finset V) (u v : V) :
    v ∈ nonCoreNeighbors G S u ↔ G.Adj u v ∧ v ∉ S := by
  simp [nonCoreNeighbors, SimpleGraph.mem_neighborFinset]

/-- Membership characterization for `weightTailFinset`. -/
@[simp]
theorem mem_weightTailFinset (W : ChungLuWeights V) (x : ℝ) (v : V) :
    v ∈ weightTailFinset W x ↔ x ≤ W.weight v := by
  classical
  simp [weightTailFinset]

/-- Membership characterization for `weightCore`. -/
@[simp]
theorem mem_weightCore (W : ChungLuWeights V) (v : V) :
    v ∈ weightCore W ↔ coreThreshold (Fintype.card V) ≤ W.weight v := by
  simp [weightCore]

/-- Membership characterization for `degreeCore`. -/
@[simp]
theorem mem_degreeCore (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ degreeCore G ↔ coreThreshold (Fintype.card V) ≤ (G.degree v : ℝ) := by
  classical
  simp [degreeCore]

/-- Membership characterization for `degreeCoreClassical`. -/
@[simp]
theorem mem_degreeCoreClassical (G : SimpleGraph V) (v : V) :
    v ∈ degreeCoreClassical G ↔ coreThreshold (Fintype.card V) ≤ (vertexDegree G v : ℝ) := by
  classical
  simp [degreeCoreClassical, vertexDegree_eq_degree]

/-- `coreNeighbors` and `nonCoreNeighbors` are disjoint. -/
theorem coreNeighbors_disjoint_nonCoreNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (S : Finset V) (u : V) :
    Disjoint (coreNeighbors G S u) (nonCoreNeighbors G S u) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2

/-- `coreNeighbors` and `nonCoreNeighbors` partition `G.neighborFinset u`. -/
theorem coreNeighbors_union_nonCoreNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (S : Finset V) (u : V) :
    coreNeighbors G S u ∪ nonCoreNeighbors G S u = G.neighborFinset u := by
  ext v
  simp only [Finset.mem_union, coreNeighbors, nonCoreNeighbors, Finset.mem_filter]
  tauto

/-- **Definition 2.2** (`\label{defn:powerlaw}`, `main.tex`, lines 520–542, 800):
a family of non-decreasing Chung–Lu weight sequences on `Fin n` following a power law with
exponent `β`, i.e. $|\{v_i : w_i \ge x\}| = \Theta(n x^{1-\beta})$ on $[1, c_\Delta \sqrt{n}]$
and $|\{v_i : w_i \ge x\}| = O(n x^{1-\beta})$ for all $x \ge 1$. -/
structure PowerLawSequenceFamily (β : ℝ) where
  /-- Chung–Lu weight sequence on `Fin n` for every $n \ge 1$. -/
  weights : ∀ n : ℕ, 1 ≤ n → ChungLuWeights (Fin n)
  /-- Weights are ordered non-decreasingly: $w_1 \le w_2 \le \dots \le w_n$. -/
  nondecreasing : ∀ n (hn : 1 ≤ n) (i j : Fin n),
    i ≤ j → (weights n hn).weight i ≤ (weights n hn).weight j
  /-- Lower asymptotic constant $c_1 > 0$. -/
  cLower : ℝ
  /-- Upper asymptotic constant $c_2 \ge c_1$. -/
  cUpper : ℝ
  /-- Top-cutoff scale $c_\Delta \in (0, 1]$ so $\Delta_n \ge c_\Delta \sqrt{n}$. -/
  maxScale : ℝ
  /-- Positivity of `cLower`. -/
  cLower_pos : 0 < cLower
  /-- `cLower ≤ cUpper`. -/
  cLower_le_cUpper : cLower ≤ cUpper
  /-- Positivity of `maxScale`. -/
  maxScale_pos : 0 < maxScale
  /-- `maxScale ≤ 1`. -/
  maxScale_le_one : maxScale ≤ 1
  /-- Threshold size $n_0 \ge 1$ above which the asymptotic bounds hold. -/
  n₀ : ℕ
  /-- `1 ≤ n₀`. -/
  n₀_ge_one : 1 ≤ n₀
  /-- Every vertex has weight at least $1$ for $n \ge n_0$. -/
  weight_ge_one : ∀ n (hn : n₀ ≤ n) (v : Fin n),
    1 ≤ (weights n (n₀_ge_one.trans hn)).weight v
  /-- Lower power-law tail bound on $[1, c_\Delta \sqrt{n}]$. -/
  tail_lower : ∀ n (hn : n₀ ≤ n) (x : ℝ), 1 ≤ x → x ≤ maxScale * Real.sqrt (n : ℝ) →
    cLower * (n : ℝ) * x ^ (1 - β) ≤
      ((weightTailFinset (weights n (n₀_ge_one.trans hn)) x).card : ℝ)
  /-- Upper power-law tail bound for all $x \ge 1$. -/
  tail_upper : ∀ n (hn : n₀ ≤ n) (x : ℝ), 1 ≤ x →
    ((weightTailFinset (weights n (n₀_ge_one.trans hn)) x).card : ℝ) ≤
      cUpper * (n : ℝ) * x ^ (1 - β)

end Definitions

section Asymptotics

/-- For `n ≥ 3`, `Real.log (n : ℝ) > 1`. -/
theorem one_lt_log_nat {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (he.trans_le h3)

/-- For `n ≥ 3`, `0 < Real.log (Real.log (n : ℝ))`. -/
theorem log_log_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.log (Real.log (n : ℝ)) :=
  Real.log_pos (one_lt_log_nat hn)

/-- For `n ≥ 3`, `0 < coreGamma n`. -/
theorem coreGamma_pos {n : ℕ} (hn : 3 ≤ n) : 0 < coreGamma n :=
  one_div_pos.mpr (log_log_pos hn)

/-- For `n ≥ 3`, `1 ≤ coreThreshold n`. -/
theorem one_le_coreThreshold {n : ℕ} (hn : 3 ≤ n) : 1 ≤ coreThreshold n := by
  rw [coreThreshold]
  exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (coreGamma_pos hn).le

/-- `Real.log (Real.log (n : ℝ))` tends to `+∞` as `n → ∞`. -/
theorem tendsto_log_log_nat :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- `coreGamma n = 1 / log log n` tends to `0` as `n → ∞`. -/
theorem tendsto_coreGamma_zero : Tendsto coreGamma atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_log_nat

/-- For any `α > 0` and `k : ℕ`, `n^(α / log log n) / (log n)^k → +∞` as `n → ∞`. -/
theorem tendsto_rpow_coreGamma_div_log_pow {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α * coreGamma n) / (Real.log (n : ℝ)) ^ k) atTop atTop := by
  -- Express via `exp (α * (log n / log log n) - k * log log n)`.
  have hinner : Tendsto (fun n : ℕ ↦
      α * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) -
        (k : ℝ) * Real.log (Real.log (n : ℝ))) atTop atTop := by
    have hlog_div : Tendsto (fun y : ℝ ↦ y / (Real.log y) ^ 2) atTop atTop := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero
      simp only [one_mul, add_zero] at h
      have hpos : ∀ᶠ y : ℝ in atTop, 0 < (Real.log y) ^ 2 / y := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
        exact div_pos (sq_pos_of_pos (Real.log_pos hy)) (zero_lt_one.trans hy)
      have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h hpos)
      exact hinv.congr' (by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with y _
        simp [inv_div])
    have hnat : Tendsto (fun n : ℕ ↦
        Real.log (n : ℝ) / (Real.log (Real.log (n : ℝ))) ^ 2) atTop atTop :=
      hlog_div.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hfact : Tendsto (fun n : ℕ ↦
        Real.log (Real.log (n : ℝ)) *
          (α * (Real.log (n : ℝ) / (Real.log (Real.log (n : ℝ))) ^ 2) - (k : ℝ))) atTop atTop :=
      tendsto_log_log_nat.atTop_mul_atTop₀
        ((hnat.const_mul_atTop hα).atTop_add tendsto_const_nhds)
    refine hfact.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hll : Real.log (Real.log (n : ℝ)) ≠ 0 := (log_log_pos hn).ne'
    field_simp [hll]
  have hexp : Tendsto (fun n : ℕ ↦
      Real.exp (α * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) -
        (k : ℝ) * Real.log (Real.log (n : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hinner
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_nat hn)
  rw [Real.exp_sub, Real.rpow_def_of_pos hn_pos, ← Real.rpow_natCast (Real.log (n : ℝ)) k,
    Real.rpow_def_of_pos hlog_pos]
  congr 1
  · congr 1; simp only [coreGamma]; ring
  · congr 1; ring

/-- For any `α > 0`, `n^(α / log log n) → +∞` as `n → ∞`. -/
theorem tendsto_rpow_coreGamma_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α * coreGamma n)) atTop atTop := by
  have h := tendsto_rpow_coreGamma_div_log_pow hα 0
  simpa using h

/-- `coreThreshold n = n^(1 / log log n)` tends to `+∞` as `n → ∞`. -/
theorem tendsto_coreThreshold_atTop : Tendsto coreThreshold atTop atTop := by
  unfold coreThreshold
  simpa using tendsto_rpow_coreGamma_atTop one_pos

/-- For any `c > 0` and `α > 0`, `n^2 * exp (-c * n^(α * coreGamma n)) → 0`. -/
theorem tendsto_sq_mul_exp_neg_rpow_coreGamma {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-(c * (n : ℝ) ^ (α * coreGamma n))))
      atTop (𝓝 0) := by
  -- Eventually `c * n^(α * coreGamma n) ≥ 3 * log n`, so the term is `≤ 1 / n`.
  have hdom : ∀ᶠ n : ℕ in atTop,
      3 * Real.log (n : ℝ) ≤ c * (n : ℝ) ^ (α * coreGamma n) := by
    have hlim := (tendsto_rpow_coreGamma_div_log_pow hα 1).const_mul_atTop hc
    filter_upwards [eventually_ge_atTop 3, hlim.eventually_ge_atTop 3] with n hn hge
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_nat hn)
    simp only [pow_one] at hge
    have h1 := (le_div_iff₀ hlog_pos).mp (by
      calc (3 : ℝ) ≤ c * ((n : ℝ) ^ (α * coreGamma n) / Real.log (n : ℝ)) := hge
        _ = c * (n : ℝ) ^ (α * coreGamma n) / Real.log (n : ℝ) := by ring)
    exact h1
  refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 3, hdom] with n hn hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp : Real.exp (-(c * (n : ℝ) ^ (α * coreGamma n))) ≤ Real.exp (-(3 * Real.log (n : ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg hge)
  have hlog3 : Real.exp (-(3 * Real.log (n : ℝ))) = ((n : ℝ) ^ 3)⁻¹ := by
    rw [Real.exp_neg, show 3 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 3) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hn_pos 3)]
  calc (n : ℝ) ^ 2 * Real.exp (-(c * (n : ℝ) ^ (α * coreGamma n)))
      ≤ (n : ℝ) ^ 2 * Real.exp (-(3 * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    _ = (n : ℝ) ^ 2 * ((n : ℝ) ^ 3)⁻¹ := by rw [hlog3]
    _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']

/-- For any `c > 0` and `δ > 0`, `n^2 * exp (-c * n^δ / (log n)^2) → 0`. -/
theorem tendsto_sq_mul_exp_neg_rpow_div_log_sq {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ 2 * Real.exp (-(c * (n : ℝ) ^ δ / (Real.log (n : ℝ)) ^ 2)))
      atTop (𝓝 0) := by
  have hratio : Tendsto (fun n : ℕ ↦
      c * (n : ℝ) ^ δ / (Real.log (n : ℝ)) ^ 3) atTop atTop := by
    have hbase := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 3 one_ne_zero
    simp only [one_mul, add_zero] at hbase
    have hcomp := hbase.comp (tendsto_rpow_atTop hδ)
    have h2 : Tendsto (fun y : ℝ ↦ (Real.log y) ^ 3 / y ^ δ) atTop (𝓝 0) := by
      have hscale := hcomp.const_mul (δ⁻¹ ^ 3)
      rw [mul_zero] at hscale
      refine hscale.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      simp only [Function.comp_apply, Real.log_rpow hy]
      field_simp [hδ.ne']
    have hpos : ∀ᶠ y : ℝ in atTop, 0 < (Real.log y) ^ 3 / y ^ δ := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      exact div_pos (pow_pos (Real.log_pos hy) 3) (Real.rpow_pos_of_pos (zero_lt_one.trans hy) δ)
    have hinv := (Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 hpos)).comp
      tendsto_natCast_atTop_atTop
    have hmul := hinv.const_mul_atTop hc
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n _
    simp only [Function.comp_apply, Pi.inv_apply, inv_div]
    ring
  refine squeeze_zero' (Eventually.of_forall fun n ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 3, hratio.eventually_ge_atTop 3] with n hn hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_nat hn)
  have hdom : 3 * Real.log (n : ℝ) ≤ c * (n : ℝ) ^ δ / (Real.log (n : ℝ)) ^ 2 := by
    have h1 := (le_div_iff₀ (pow_pos hlog_pos 3)).mp hge
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    linarith [show 3 * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 2 =
      3 * (Real.log (n : ℝ)) ^ 3 by ring]
  have hexp : Real.exp (-(c * (n : ℝ) ^ δ / (Real.log (n : ℝ)) ^ 2)) ≤
      Real.exp (-(3 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hdom)
  have hlog3 : Real.exp (-(3 * Real.log (n : ℝ))) = ((n : ℝ) ^ 3)⁻¹ := by
    rw [Real.exp_neg, show 3 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 3) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hn_pos 3)]
  calc (n : ℝ) ^ 2 * Real.exp (-(c * (n : ℝ) ^ δ / (Real.log (n : ℝ)) ^ 2))
      ≤ (n : ℝ) ^ 2 * Real.exp (-(3 * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    _ = (n : ℝ) ^ 2 * ((n : ℝ) ^ 3)⁻¹ := by rw [hlog3]
    _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']

/-- For any `c > 0` and `α > 0`, `coreThreshold n ≤ c * √n` eventually. -/
theorem eventually_coreThreshold_le_mul_sqrt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, coreThreshold n ≤ c * Real.sqrt (n : ℝ) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - coreGamma n)) atTop atTop := by
    have hsub : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) ≤ 1 / 2 - coreGamma n := by
      have hev := tendsto_coreGamma_zero.eventually
        (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [hev] with n hn
      linarith
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 1, hsub] with n hn hge
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hge) hpow
  filter_upwards [eventually_ge_atTop 1, h1.eventually_ge_atTop (1 / c)] with n hn hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [coreThreshold, Real.sqrt_eq_rpow]
  have hmul : 1 ≤ c * (n : ℝ) ^ (1 / 2 - coreGamma n) := by
    have := mul_le_mul_of_nonneg_left hge hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  calc (n : ℝ) ^ coreGamma n
      = (n : ℝ) ^ coreGamma n * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) ^ coreGamma n * (c * (n : ℝ) ^ (1 / 2 - coreGamma n)) :=
        mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos hn_pos _).le
    _ = c * ((n : ℝ) ^ coreGamma n * (n : ℝ) ^ (1 / 2 - coreGamma n)) := by ring
    _ = c * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; congr 2; ring

end Asymptotics

section DyadicBounds

variable {V : Type*} [Fintype V]

/-- Dyadic shell upper bound for `∑_{w_v < B} w_v^p` given a power-law upper tail bound. -/
theorem dyadic_sum_pow_le (W : ChungLuWeights V) {p C β B : ℝ} {K : ℕ}
    (hp : 0 ≤ p) (hBK : B ≤ (2 : ℝ) ^ K)
    (hw_ge : ∀ v : V, 1 ≤ W.weight v)
    (htail : ∀ x : ℝ, 1 ≤ x → ((weightTailFinset W x).card : ℝ) ≤ C * x ^ (1 - β)) :
    (∑ v ∈ Finset.univ.filter (fun v : V ↦ W.weight v < B), (W.weight v) ^ p) ≤
      (2 : ℝ) ^ p * C * ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (p + 1 - β)) ^ j := by
  classical
  let S : Finset V := Finset.univ.filter fun v : V ↦ W.weight v < B
  let shell : ℕ → Finset V := fun j ↦
    S.filter fun v ↦ (2 : ℝ) ^ j ≤ W.weight v ∧ W.weight v < (2 : ℝ) ^ (j + 1)
  have hcover : S ⊆ (Finset.range K).biUnion shell := by
    intro v hv
    have hvB : W.weight v < B := (Finset.mem_filter.mp hv).2
    have hv1 : 1 ≤ W.weight v := hw_ge v
    have hlt2K : W.weight v < (2 : ℝ) ^ K := hvB.trans_le hBK
    let j : ℕ := Nat.log 2 ⌊W.weight v⌋₊
    have hfl_ge1 : 1 ≤ ⌊W.weight v⌋₊ := Nat.le_floor (by exact_mod_cast hv1)
    have hj_le : (2 : ℝ) ^ j ≤ W.weight v := by
      have h1 : 2 ^ j ≤ ⌊W.weight v⌋₊ := Nat.pow_log_le_self 2 (by omega)
      calc (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := by norm_cast
        _ ≤ (⌊W.weight v⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ W.weight v := Nat.floor_le (by linarith)
    have hj_lt : W.weight v < (2 : ℝ) ^ (j + 1) := by
      have h1 : ⌊W.weight v⌋₊ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : (⌊W.weight v⌋₊ + 1 : ℕ) ≤ 2 ^ (j + 1) := h1
      calc W.weight v < (⌊W.weight v⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        _ ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast h2
        _ = (2 : ℝ) ^ (j + 1) := by norm_cast
    have hjK : j < K := by
      by_contra hge
      push Not at hge
      have hpow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
      linarith
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjK,
      Finset.mem_filter.mpr ⟨hv, hj_le, hj_lt⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) shell := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    have h₁ := (Finset.mem_filter.mp hv₁).2
    have h₂ := (Finset.mem_filter.mp hv₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt
      linarith
    · have hpow : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ j₁ :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgt
      linarith
  have hsum_le : ∑ v ∈ S, (W.weight v) ^ p ≤
      ∑ j ∈ Finset.range K, ∑ v ∈ shell j, (W.weight v) ^ p := by
    calc ∑ v ∈ S, (W.weight v) ^ p
        ≤ ∑ v ∈ (Finset.range K).biUnion shell, (W.weight v) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun v _ _ ↦
            Real.rpow_nonneg (W.weight_nonneg v) p
      _ = ∑ j ∈ Finset.range K, ∑ v ∈ shell j, (W.weight v) ^ p :=
          Finset.sum_biUnion hdisj
  refine hsum_le.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hshell_sub : shell j ⊆ weightTailFinset W ((2 : ℝ) ^ j) := by
    intro v hv
    rw [mem_weightTailFinset]
    exact (Finset.mem_filter.mp hv).2.1
  have hcard : ((shell j).card : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ (1 - β) := by
    calc ((shell j).card : ℝ)
        ≤ ((weightTailFinset W ((2 : ℝ) ^ j)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hshell_sub
      _ ≤ C * ((2 : ℝ) ^ j) ^ (1 - β) := htail ((2 : ℝ) ^ j) h2j_ge1
  have hterm : ∑ v ∈ shell j, (W.weight v) ^ p ≤
      ((shell j).card : ℝ) * ((2 : ℝ) ^ (j + 1)) ^ p := by
    calc ∑ v ∈ shell j, (W.weight v) ^ p
        ≤ ∑ _v ∈ shell j, ((2 : ℝ) ^ (j + 1)) ^ p := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          exact Real.rpow_le_rpow (W.weight_nonneg v) (Finset.mem_filter.mp hv).2.2.le hp
      _ = ((shell j).card : ℝ) * ((2 : ℝ) ^ (j + 1)) ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ v ∈ shell j, (W.weight v) ^ p
      ≤ ((shell j).card : ℝ) * ((2 : ℝ) ^ (j + 1)) ^ p := hterm
    _ ≤ (C * ((2 : ℝ) ^ j) ^ (1 - β)) * ((2 : ℝ) ^ (j + 1)) ^ p :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) p)
    _ = (2 : ℝ) ^ p * C * ((2 : ℝ) ^ (p + 1 - β)) ^ j := by
        have h2pos : (0 : ℝ) < 2 := by norm_num
        rw [pow_succ, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul h2pos.le,
          ← Real.rpow_mul h2pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ (p + 1 - β)) j,
          ← Real.rpow_mul h2pos.le]
        have hcomb : (2 : ℝ) ^ ((j : ℝ) * (1 - β)) * (2 : ℝ) ^ ((j : ℝ) * p) =
            (2 : ℝ) ^ ((p + 1 - β) * (j : ℝ)) := by
          rw [← Real.rpow_add h2pos]; congr 1; ring
        calc C * (2 : ℝ) ^ ((j : ℝ) * (1 - β)) * ((2 : ℝ) ^ ((j : ℝ) * p) * (2 : ℝ) ^ p)
            = (2 : ℝ) ^ p * C * ((2 : ℝ) ^ ((j : ℝ) * (1 - β)) * (2 : ℝ) ^ ((j : ℝ) * p)) := by
              ring
          _ = (2 : ℝ) ^ p * C * (2 : ℝ) ^ ((p + 1 - β) * (j : ℝ)) := by rw [hcomb]

/-- For a power-law family with `β ≥ 2`, every vertex weight is at most `cUpper * n`. -/
theorem PowerLawSequenceFamily.weight_le_cUpper_mul_n {β : ℝ} (hβ : 2 ≤ β)
    (F : PowerLawSequenceFamily β) {n : ℕ} (hn : F.n₀ ≤ n) (v : Fin n) :
    (F.weights n (F.n₀_ge_one.trans hn)).weight v ≤ F.cUpper * (n : ℝ) := by
  let W := F.weights n (F.n₀_ge_one.trans hn)
  have hw1 : 1 ≤ W.weight v := F.weight_ge_one n hn v
  have hcard1 : (1 : ℝ) ≤ ((weightTailFinset W (W.weight v)).card : ℝ) := by
    have hmem : v ∈ weightTailFinset W (W.weight v) := (mem_weightTailFinset W _ v).mpr le_rfl
    exact_mod_cast Finset.card_pos.mpr ⟨v, hmem⟩
  have hup := F.tail_upper n hn (W.weight v) hw1
  have hpow : (W.weight v) ^ (1 - β) ≤ (W.weight v) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
  have hinv : (W.weight v) ^ (-1 : ℝ) = (W.weight v)⁻¹ := Real.rpow_neg_one (W.weight v)
  have hstep : 1 ≤ F.cUpper * (n : ℝ) * (W.weight v)⁻¹ := by
    have hcn : 0 ≤ F.cUpper * (n : ℝ) :=
      mul_nonneg (F.cLower_pos.le.trans F.cLower_le_cUpper) (Nat.cast_nonneg n)
    calc (1 : ℝ) ≤ ((weightTailFinset W (W.weight v)).card : ℝ) := hcard1
      _ ≤ F.cUpper * (n : ℝ) * (W.weight v) ^ (1 - β) := hup
      _ ≤ F.cUpper * (n : ℝ) * (W.weight v) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow hcn
      _ = F.cUpper * (n : ℝ) * (W.weight v)⁻¹ := by rw [hinv]
  have hwpos : 0 < W.weight v := zero_lt_one.trans_le hw1
  have := mul_le_mul_of_nonneg_right hstep hwpos.le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ hwpos.ne', mul_one] at this
  exact this

/-- For a power-law family with `β ≥ 2`, `totalWeight ≥ n` for `n ≥ n₀`. -/
theorem PowerLawSequenceFamily.n_le_totalWeight {β : ℝ} (F : PowerLawSequenceFamily β)
    {n : ℕ} (hn : F.n₀ ≤ n) :
    (n : ℝ) ≤ totalWeight (F.weights n (F.n₀_ge_one.trans hn)) := by
  calc (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ v : Fin n, (F.weights n (F.n₀_ge_one.trans hn)).weight v :=
        Finset.sum_le_sum fun v _ ↦ F.weight_ge_one n hn v
    _ = totalWeight (F.weights n (F.n₀_ge_one.trans hn)) :=
        (volume_eq_sum _ _).symm.trans (volume_univ _)

/-- For a power-law family with `β > 2`, the total weight satisfies $W = O(n)$. -/
theorem PowerLawSequenceFamily.totalWeight_le_mul_linear {β : ℝ} (hβ : 2 < β)
    (F : PowerLawSequenceFamily β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (hn : F.n₀ ≤ n),
      totalWeight (F.weights n (F.n₀_ge_one.trans hn)) ≤ C * (n : ℝ) := by
  have hr_lt : (2 : ℝ) ^ (2 - β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr_pos : 0 < (2 : ℝ) ^ (2 - β) := Real.rpow_pos_of_pos (by norm_num) _
  have h1r : 0 < 1 - (2 : ℝ) ^ (2 - β) := sub_pos.mpr hr_lt
  have hcU : 0 < F.cUpper := F.cLower_pos.trans_le F.cLower_le_cUpper
  refine ⟨2 * F.cUpper / (1 - (2 : ℝ) ^ (2 - β)), by positivity, fun n hn ↦ ?_⟩
  let W := F.weights n (F.n₀_ge_one.trans hn)
  let B : ℝ := F.cUpper * (n : ℝ) + 1
  let K : ℕ := Nat.clog 2 (Nat.ceil B + 1)
  have hBK : B ≤ (2 : ℝ) ^ K := by
    have h1 : Nat.ceil B + 1 ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) _
    calc B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      _ ≤ ((Nat.ceil B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      _ ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (2 : ℝ) ^ K := by norm_cast
  have hflt : Finset.univ.filter (fun v : Fin n ↦ W.weight v < B) = Finset.univ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    linarith [F.weight_le_cUpper_mul_n hβ.le hn v]
  have hdy := dyadic_sum_pow_le W (p := 1) (C := F.cUpper * (n : ℝ)) (β := β) (B := B) (K := K)
    zero_le_one hBK (fun v ↦ F.weight_ge_one n hn v)
    (fun x hx ↦ by simpa [mul_assoc] using F.tail_upper n hn x hx)
  rw [hflt] at hdy
  have hsum : ∑ v : Fin n, (W.weight v) ^ (1 : ℝ) = totalWeight W := by
    simp only [Real.rpow_one]
    exact (volume_eq_sum W Finset.univ).symm.trans (volume_univ W)
  rw [hsum, Real.rpow_one] at hdy
  have hgeom : ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (1 + 1 - β)) ^ j ≤
      1 / (1 - (2 : ℝ) ^ (2 - β)) := by
    rw [show (1 + 1 - β : ℝ) = 2 - β by ring, geom_sum_eq hr_lt.ne]
    have heq : (((2 : ℝ) ^ (2 - β)) ^ K - 1) / ((2 : ℝ) ^ (2 - β) - 1) =
        (1 - ((2 : ℝ) ^ (2 - β)) ^ K) / (1 - (2 : ℝ) ^ (2 - β)) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le K]) h1r.le
  calc totalWeight W
      ≤ 2 * (F.cUpper * (n : ℝ)) * ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (1 + 1 - β)) ^ j := hdy
    _ ≤ 2 * (F.cUpper * (n : ℝ)) * (1 / (1 - (2 : ℝ) ^ (2 - β))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * F.cUpper / (1 - (2 : ℝ) ^ (2 - β)) * (n : ℝ) := by ring

/-- For any power-law family with `β ≥ 2`, the total weight satisfies $W = O(n \log n)$
(holding uniformly at $\beta = 2$ as well as $\beta > 2$). -/
theorem PowerLawSequenceFamily.totalWeight_le_mul_log {β : ℝ} (hβ : 2 ≤ β)
    (F : PowerLawSequenceFamily β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ hn : F.n₀ ≤ n,
        totalWeight (F.weights n (F.n₀_ge_one.trans hn)) ≤ C * (n : ℝ) * Real.log (n : ℝ) := by
  have hcU : 0 < F.cUpper := F.cLower_pos.trans_le F.cLower_le_cUpper
  refine ⟨12 * F.cUpper, by positivity, ?_⟩
  have hB : ∀ᶠ n : ℕ in atTop, F.cUpper * (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) - F.cUpper - 2 / (n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).neg
    filter_upwards [eventually_ge_atTop 3, hlim.eventually_ge_atTop 0] with n hn hge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul := mul_le_mul_of_nonneg_left hge hn_pos.le
    have heq : (n : ℝ) * ((n : ℝ) - F.cUpper - 2 / (n : ℝ)) =
        (n : ℝ) ^ 2 - F.cUpper * (n : ℝ) - 2 := by field_simp [hn_pos.ne']
    linarith
  filter_upwards [eventually_ge_atTop 3, hB] with n hn3 hBn hn
  let W := F.weights n (F.n₀_ge_one.trans hn)
  let B : ℝ := F.cUpper * (n : ℝ) + 1
  let K : ℕ := Nat.clog 2 (Nat.ceil B + 1)
  have hBK : B ≤ (2 : ℝ) ^ K := by
    have h1 : Nat.ceil B + 1 ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) _
    calc B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      _ ≤ ((Nat.ceil B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      _ ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (2 : ℝ) ^ K := by norm_cast
  have hflt : Finset.univ.filter (fun v : Fin n ↦ W.weight v < B) = Finset.univ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    linarith [F.weight_le_cUpper_mul_n hβ hn v]
  have hdy := dyadic_sum_pow_le W (p := 1) (C := F.cUpper * (n : ℝ)) (β := β) (B := B) (K := K)
    zero_le_one hBK (fun v ↦ F.weight_ge_one n hn v)
    (fun x hx ↦ by simpa [mul_assoc] using F.tail_upper n hn x hx)
  rw [hflt] at hdy
  have hsum : ∑ v : Fin n, (W.weight v) ^ (1 : ℝ) = totalWeight W := by
    simp only [Real.rpow_one]
    exact (volume_eq_sum W Finset.univ).symm.trans (volume_univ W)
  rw [hsum, Real.rpow_one] at hdy
  have hr_le : (2 : ℝ) ^ (1 + 1 - β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hsum_le_K : ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (1 + 1 - β)) ^ j ≤ (K : ℝ) := by
    calc ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (1 + 1 - β)) ^ j
        ≤ ∑ _j ∈ Finset.range K, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ pow_le_one₀ (Real.rpow_nonneg (by norm_num) _) hr_le
      _ = (K : ℝ) := by simp
  have hK_le : (K : ℝ) ≤ 6 * Real.log (n : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn : 1 < Real.log (n : ℝ) := one_lt_log_nat hn3
    by_cases hK0 : K = 0
    · rw [hK0, Nat.cast_zero]; linarith
    · have hBpos : 0 < B := by positivity
      have hceil_pos : 0 < Nat.ceil B := Nat.ceil_pos.mpr hBpos
      have hlt : 2 ^ (K - 1) < Nat.ceil B + 1 :=
        Nat.pow_pred_clog_lt_self 2 (by omega)
      have hceil_lt : (Nat.ceil B : ℝ) < B + 1 := Nat.ceil_lt_add_one hBpos.le
      have h2K' : (2 : ℝ) ^ (K - 1) ≤ 2 * (n : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ^ (K - 1) ≤ (Nat.ceil B : ℝ) + 1 := by exact_mod_cast hlt.le
        have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          nlinarith
        linarith
      have hlog_ineq : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 2 + 2 * Real.log (n : ℝ) := by
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (K - 1) := by positivity
        have hlog := Real.log_le_log hpos1 h2K'
        rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
        norm_num at hlog
        linarith
      have hK_nat : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
        have : K = K - 1 + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hK0)).symm
        exact_mod_cast this
      have hK_step : ((K - 1 : ℕ) : ℝ) ≤ 1 + 2 * Real.log (n : ℝ) / Real.log 2 := by
        have h1 : ((K - 1 : ℕ) : ℝ) ≤ (Real.log 2 + 2 * Real.log (n : ℝ)) / Real.log 2 :=
          (le_div_iff₀ (by linarith : (0 : ℝ) < Real.log 2)).mpr hlog_ineq
        calc ((K - 1 : ℕ) : ℝ)
            ≤ (Real.log 2 + 2 * Real.log (n : ℝ)) / Real.log 2 := h1
          _ = 1 + 2 * Real.log (n : ℝ) / Real.log 2 := by
              rw [add_div, div_self (by linarith)]
      have hdiv : 2 * Real.log (n : ℝ) / Real.log 2 ≤ 4 * Real.log (n : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
  calc totalWeight W
      ≤ 2 * (F.cUpper * (n : ℝ)) * ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (1 + 1 - β)) ^ j := hdy
    _ ≤ 2 * (F.cUpper * (n : ℝ)) * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le_K (by positivity)
    _ ≤ 2 * (F.cUpper * (n : ℝ)) * (6 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hK_le (by positivity)
    _ = 12 * F.cUpper * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Second-moment upper bound below threshold `T ≥ 1` for `2 ≤ β < 3`:
$\sum_{w_v < T} w_v^2 \le C \cdot n \cdot T^{3-\beta}$. -/
theorem PowerLawSequenceFamily.volumePow_two_lt_le {β : ℝ} (hβ3 : β < 3)
    (F : PowerLawSequenceFamily β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n (hn : F.n₀ ≤ n) {T : ℝ}, 1 ≤ T →
      (∑ v ∈ Finset.univ.filter (fun v : Fin n ↦
          (F.weights n (F.n₀_ge_one.trans hn)).weight v < T),
        ((F.weights n (F.n₀_ge_one.trans hn)).weight v) ^ 2) ≤
        C * (n : ℝ) * T ^ (3 - β) := by
  have hcU : 0 < F.cUpper := F.cLower_pos.trans_le F.cLower_le_cUpper
  have h3β : 0 < 3 - β := sub_pos.mpr hβ3
  have hr_gt : 1 < (2 : ℝ) ^ (3 - β) := Real.one_lt_rpow (by norm_num) h3β
  have hr_sub : 0 < (2 : ℝ) ^ (3 - β) - 1 := sub_pos.mpr hr_gt
  let C : ℝ := 4 * F.cUpper * (4 : ℝ) ^ (3 - β) / ((2 : ℝ) ^ (3 - β) - 1)
  refine ⟨C, by positivity, fun n hn T hT ↦ ?_⟩
  let W := F.weights n (F.n₀_ge_one.trans hn)
  let K : ℕ := Nat.clog 2 (Nat.ceil T + 1)
  have hTK : T ≤ (2 : ℝ) ^ K := by
    have h1 : Nat.ceil T + 1 ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) _
    calc T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
      _ ≤ ((Nat.ceil T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      _ ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (2 : ℝ) ^ K := by norm_cast
  have h2K_le : (2 : ℝ) ^ K ≤ 4 * T := by
    by_cases hK0 : K = 0
    · rw [hK0, pow_zero]; linarith
    · have hceil_pos : 0 < Nat.ceil T := Nat.ceil_pos.mpr (by linarith)
      have hlt : 2 ^ (K - 1) < Nat.ceil T + 1 :=
        Nat.pow_pred_clog_lt_self 2 (by omega)
      have hceil : (Nat.ceil T : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
      have hpred : (2 : ℝ) ^ (K - 1) ≤ 2 * T := by
        have h1 : (2 : ℝ) ^ (K - 1) ≤ (Nat.ceil T : ℝ) := by
          have : 2 ^ (K - 1) ≤ Nat.ceil T := Nat.lt_succ_iff.mp hlt
          exact_mod_cast this
        linarith
      have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hK0), pow_succ']
      linarith
  have hdy := dyadic_sum_pow_le W (p := 2) (C := F.cUpper * (n : ℝ)) (β := β) (B := T) (K := K)
    (by norm_num) hTK (fun v ↦ F.weight_ge_one n hn v)
    (fun x hx ↦ by simpa [mul_assoc] using F.tail_upper n hn x hx)
  have hpow2 : ∀ v : Fin n, (W.weight v) ^ (2 : ℝ) = (W.weight v) ^ 2 := fun v ↦
    Real.rpow_two (W.weight v)
  simp_rw [hpow2] at hdy
  rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, show (2 + 1 - β : ℝ) = 3 - β by ring] at hdy
  have hgeom : ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (3 - β)) ^ j ≤
      (4 : ℝ) ^ (3 - β) * T ^ (3 - β) / ((2 : ℝ) ^ (3 - β) - 1) := by
    rw [geom_sum_eq hr_gt.ne']
    have hpowK : ((2 : ℝ) ^ (3 - β)) ^ K ≤ (4 : ℝ) ^ (3 - β) * T ^ (3 - β) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 - β)) K, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast,
        ← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by positivity) h2K_le h3β.le
    gcongr
    linarith
  calc ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ W.weight v < T), (W.weight v) ^ 2
      ≤ 4 * (F.cUpper * (n : ℝ)) * ∑ j ∈ Finset.range K, ((2 : ℝ) ^ (3 - β)) ^ j := hdy
    _ ≤ 4 * (F.cUpper * (n : ℝ)) *
          ((4 : ℝ) ^ (3 - β) * T ^ (3 - β) / ((2 : ℝ) ^ (3 - β) - 1)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C * (n : ℝ) * T ^ (3 - β) := by simp only [C]; ring

/-- Lower bound on the cardinality of a weight annulus $\{v : a \le w_v < L a\}$
for $L = (2 c_2 / c_1)^{1/(\beta - 1)}$. -/
theorem PowerLawSequenceFamily.annulus_card_ge {β : ℝ} (hβ1 : 1 < β)
    (F : PowerLawSequenceFamily β) {n : ℕ} (hn : F.n₀ ≤ n) {a : ℝ}
    (ha1 : 1 ≤ a) (ha_hi : (2 * F.cUpper / F.cLower) ^ ((β - 1)⁻¹) * a ≤ F.maxScale * Real.sqrt n) :
    (F.cLower / 2) * (n : ℝ) * a ^ (1 - β) ≤
      ((Finset.univ.filter fun v : Fin n ↦
        a ≤ (F.weights n (F.n₀_ge_one.trans hn)).weight v ∧
        (F.weights n (F.n₀_ge_one.trans hn)).weight v <
          (2 * F.cUpper / F.cLower) ^ ((β - 1)⁻¹) * a).card : ℝ) := by
  let W := F.weights n (F.n₀_ge_one.trans hn)
  let L : ℝ := (2 * F.cUpper / F.cLower) ^ ((β - 1)⁻¹)
  have hcL : 0 < F.cLower := F.cLower_pos
  have hcU : 0 < F.cUpper := F.cLower_pos.trans_le F.cLower_le_cUpper
  have hratio_ge : 1 ≤ 2 * F.cUpper / F.cLower := by
    rw [one_le_div hcL]; linarith [F.cLower_le_cUpper]
  have hL_ge1 : 1 ≤ L := Real.one_le_rpow hratio_ge (inv_nonneg.mpr (sub_nonneg.mpr hβ1.le))
  have ha_le_hi : a ≤ F.maxScale * Real.sqrt n := by nlinarith
  have hLa_ge1 : 1 ≤ L * a := one_le_mul_of_one_le_of_one_le hL_ge1 ha1
  have hlo := F.tail_lower n hn a ha1 ha_le_hi
  have hhi := F.tail_upper n hn (L * a) hLa_ge1
  have hL_pow : L ^ (1 - β) = F.cLower / (2 * F.cUpper) := by
    have hpos : 0 < 2 * F.cUpper / F.cLower := by positivity
    simp only [L]
    rw [← Real.rpow_mul hpos.le,
      show (β - 1)⁻¹ * (1 - β) = -1 by field_simp [(sub_pos.mpr hβ1).ne']; ring,
      Real.rpow_neg_one, inv_div]
  have hsub : weightTailFinset W (L * a) ⊆ weightTailFinset W a := by
    intro v hv
    rw [mem_weightTailFinset] at hv ⊢
    exact (le_mul_of_one_le_left (by linarith) hL_ge1).trans hv
  have hsdiff : weightTailFinset W a \ weightTailFinset W (L * a) =
      Finset.univ.filter fun v : Fin n ↦ a ≤ W.weight v ∧ W.weight v < L * a := by
    ext v
    simp only [Finset.mem_sdiff, mem_weightTailFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, not_le]
  have hcard : ((Finset.univ.filter fun v : Fin n ↦ a ≤ W.weight v ∧ W.weight v < L * a).card : ℝ) =
      ((weightTailFinset W a).card : ℝ) - ((weightTailFinset W (L * a)).card : ℝ) := by
    rw [← hsdiff, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hcard]
  have hmul_rpow : (L * a) ^ (1 - β) = L ^ (1 - β) * a ^ (1 - β) :=
    Real.mul_rpow (by linarith) (by linarith)
  rw [hmul_rpow, hL_pow] at hhi
  have hsimp : F.cUpper * (n : ℝ) * (F.cLower / (2 * F.cUpper) * a ^ (1 - β)) =
      (F.cLower / 2) * (n : ℝ) * a ^ (1 - β) := by
    field_simp [hcU.ne']
  linarith

end DyadicBounds

section CanonicalPowerLaw

/-- Explicit Chung–Lu power-law weight function on `Fin n` for `β > 1` and `n ≥ 1`:
$w_i = \min\!\left(\sqrt{n},\; \left(\frac{n}{n - i}\right)^{1/(\beta - 1)}\right)$. -/
noncomputable def canonicalWeightFn (β : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  min (Real.sqrt (n : ℝ)) (((n : ℝ) / ((n - i.1 : ℕ) : ℝ)) ^ ((β - 1)⁻¹))

/-- Every canonical weight is at least `1` (for `n ≥ 1` and `β > 1`). -/
theorem one_le_canonicalWeightFn {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    1 ≤ canonicalWeightFn β n i := by
  rw [canonicalWeightFn]
  refine le_min ?_ ?_
  · rw [Real.one_le_sqrt]; exact_mod_cast hn
  · refine Real.one_le_rpow ?_ (inv_nonneg.mpr (sub_nonneg.mpr hβ.le))
    have hpos : (0 : ℝ) < ((n - i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt i.2
    rw [one_le_div hpos]
    exact_mod_cast Nat.sub_le n i.1

/-- Every canonical weight is at most `√n`. -/
theorem canonicalWeightFn_le_sqrt (β : ℝ) (n : ℕ) (i : Fin n) :
    canonicalWeightFn β n i ≤ Real.sqrt (n : ℝ) :=
  min_le_left _ _

/-- The minimum-index vertex `0` has canonical weight `1`. -/
theorem canonicalWeightFn_zero {β : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    canonicalWeightFn β n ⟨0, hn⟩ = 1 := by
  rw [canonicalWeightFn]
  simp only [Nat.sub_zero, div_self (show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)),
    Real.one_rpow]
  exact min_eq_right (by rw [Real.one_le_sqrt]; exact_mod_cast hn)

/-- The canonical weight sequence is non-decreasing. -/
theorem canonicalWeightFn_mono {β : ℝ} (hβ : 1 < β) (n : ℕ) {i j : Fin n} (hij : i ≤ j) :
    canonicalWeightFn β n i ≤ canonicalWeightFn β n j := by
  rw [canonicalWeightFn, canonicalWeightFn]
  refine min_le_min_left _ ?_
  refine Real.rpow_le_rpow (by positivity) ?_ (inv_nonneg.mpr (sub_nonneg.mpr hβ.le))
  have hpos_j : (0 : ℝ) < ((n - j.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt j.2
  have hle : ((n - j.1 : ℕ) : ℝ) ≤ ((n - i.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left (Fin.le_def.mp hij) n
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hpos_j hle

/-- Canonical `ChungLuWeights (Fin n)` constructed from `canonicalWeightFn`. -/
noncomputable def canonicalPowerLawWeights {β : ℝ} (hβ : 1 < β) (n : ℕ) (hn : 1 ≤ n) :
    ChungLuWeights (Fin n) where
  weight := canonicalWeightFn β n
  weight_nonneg := fun i ↦ zero_le_one.trans (one_le_canonicalWeightFn hβ hn i)
  totalWeight_pos := by
    have hsum : (n : ℝ) ≤ ∑ i : Fin n, canonicalWeightFn β n i := by
      calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin n, canonicalWeightFn β n i :=
            Finset.sum_le_sum fun i _ ↦ one_le_canonicalWeightFn hβ hn i
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  max_sq_le_total := fun i ↦ by
    have hsum : (n : ℝ) ≤ ∑ j : Fin n, canonicalWeightFn β n j := by
      calc (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin n, canonicalWeightFn β n j :=
            Finset.sum_le_sum fun j _ ↦ one_le_canonicalWeightFn hβ hn j
    have hsq : (canonicalWeightFn β n i) ^ 2 ≤ (n : ℝ) := by
      have h0 : 0 ≤ canonicalWeightFn β n i := zero_le_one.trans (one_le_canonicalWeightFn hβ hn i)
      calc (canonicalWeightFn β n i) ^ 2
          ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
            nlinarith [canonicalWeightFn_le_sqrt β n i, Real.sqrt_nonneg (n : ℝ)]
        _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    linarith

/-- Exact tail count of `canonicalPowerLawWeights`: for $1 \le x \le \sqrt{n}$,
$|\{i \in \mathrm{Fin}\, n : w_i \ge x\}| = \lfloor n x^{1-\beta} \rfloor$. -/
theorem canonicalPowerLawWeights_tail_card {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx1 : 1 ≤ x) (hx_hi : x ≤ Real.sqrt (n : ℝ)) :
    (weightTailFinset (canonicalPowerLawWeights hβ n hn) x).card =
      ⌊(n : ℝ) * x ^ (1 - β)⌋₊ := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hiff : ∀ i : Fin n,
      i ∈ weightTailFinset (canonicalPowerLawWeights hβ n hn) x ↔
        n - i.1 ≤ ⌊(n : ℝ) * x ^ (1 - β)⌋₊ := fun i ↦ by
    rw [mem_weightTailFinset]
    change x ≤ canonicalWeightFn β n i ↔ _
    rw [canonicalWeightFn, le_min_iff]
    have hk_pos : (0 : ℝ) < ((n - i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt i.2
    have hrpow : x ≤ ((n : ℝ) / ((n - i.1 : ℕ) : ℝ)) ^ ((β - 1)⁻¹) ↔
        ((n - i.1 : ℕ) : ℝ) ≤ (n : ℝ) * x ^ (1 - β) := by
      constructor
      · intro h
        have h1 := Real.rpow_le_rpow hx_pos.le h hβ1.le
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ1.ne', Real.rpow_one] at h1
        have h2 := (le_div_iff₀ hk_pos).mp h1
        have h3 : x ^ (β - 1) * x ^ (1 - β) = 1 := by
          rw [← Real.rpow_add hx_pos, show (β - 1) + (1 - β) = 0 by ring, Real.rpow_zero]
        have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hx_pos (1 - β)).le
        calc ((n - i.1 : ℕ) : ℝ)
            = ((n - i.1 : ℕ) : ℝ) * (x ^ (β - 1) * x ^ (1 - β)) := by rw [h3, mul_one]
          _ = x ^ (β - 1) * ((n - i.1 : ℕ) : ℝ) * x ^ (1 - β) := by ring
          _ ≤ (n : ℝ) * x ^ (1 - β) := hmul
      · intro h
        have h3 : x ^ (β - 1) * x ^ (1 - β) = 1 := by
          rw [← Real.rpow_add hx_pos, show (β - 1) + (1 - β) = 0 by ring, Real.rpow_zero]
        have h2 : x ^ (β - 1) * ((n - i.1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hx_pos (β - 1)).le
          calc x ^ (β - 1) * ((n - i.1 : ℕ) : ℝ)
              ≤ x ^ (β - 1) * ((n : ℝ) * x ^ (1 - β)) := hmul
            _ = (n : ℝ) * (x ^ (β - 1) * x ^ (1 - β)) := by ring
            _ = (n : ℝ) := by rw [h3, mul_one]
        have h1 : x ^ (β - 1) ≤ (n : ℝ) / ((n - i.1 : ℕ) : ℝ) := (le_div_iff₀ hk_pos).mpr h2
        have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) h1 (inv_nonneg.mpr hβ1.le)
        rwa [← Real.rpow_mul hx_pos.le, mul_inv_cancel₀ hβ1.ne', Real.rpow_one] at h4
    rw [and_iff_right hx_hi, hrpow]
    exact (Nat.le_floor_iff (by positivity)).symm
  -- Biject the tail finset with `Finset.Icc 1 ⌊n * x^(1-β)⌋₊`.
  have hfl_le : ⌊(n : ℝ) * x ^ (1 - β)⌋₊ ≤ n := by
    refine Nat.floor_le_of_le ?_
    have hx_pow : x ^ (1 - β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    nlinarith
  have hcard_eq : (weightTailFinset (canonicalPowerLawWeights hβ n hn) x).card =
      (Finset.Icc 1 ⌊(n : ℝ) * x ^ (1 - β)⌋₊).card := by
    refine Finset.card_bij (fun i _ ↦ n - i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt i.2, (hiff i).mp hi⟩
    · intro i _ j _ hij
      exact Fin.ext (by omega)
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      refine ⟨⟨n - k, by omega⟩, ?_, by simp only; omega⟩
      rw [hiff]
      simp only
      omega
  rw [hcard_eq, Nat.card_Icc]
  omega

/-- Upper tail bound of `canonicalPowerLawWeights` for ALL `x ≥ 1` (with constant `1`). -/
theorem canonicalPowerLawWeights_tail_upper {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx1 : 1 ≤ x) :
    ((weightTailFinset (canonicalPowerLawWeights hβ n hn) x).card : ℝ) ≤
      1 * (n : ℝ) * x ^ (1 - β) := by
  by_cases hx_hi : x ≤ Real.sqrt (n : ℝ)
  · rw [canonicalPowerLawWeights_tail_card hβ hn hx1 hx_hi, one_mul]
    exact Nat.floor_le (by positivity)
  · push Not at hx_hi
    have hempty : weightTailFinset (canonicalPowerLawWeights hβ n hn) x = ∅ := by
      ext i
      simp only [mem_weightTailFinset, Finset.notMem_empty, iff_false, not_le]
      exact (canonicalWeightFn_le_sqrt β n i).trans_lt hx_hi
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Explicit canonical `PowerLawSequenceFamily β` for every `β ∈ [2, 3)` (`cLower = 1/2`,
`cUpper = 1`, `maxScale = 1`). -/
noncomputable def canonicalPowerLawFamily {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3) :
    PowerLawSequenceFamily β where
  weights := canonicalPowerLawWeights (by linarith)
  nondecreasing := fun n _ _ _ hij ↦ canonicalWeightFn_mono (by linarith) n hij
  cLower := 1 / 2
  cUpper := 1
  maxScale := 1
  cLower_pos := by norm_num
  cLower_le_cUpper := by norm_num
  maxScale_pos := by norm_num
  maxScale_le_one := le_rfl
  n₀ := max 1 (Nat.ceil ((2 : ℝ) ^ (2 / (3 - β))))
  n₀_ge_one := le_max_left _ _
  weight_ge_one := fun n hn v ↦
    one_le_canonicalWeightFn (by linarith) ((le_max_left _ _).trans hn) v
  tail_lower := fun n hn x hx1 hx_hi ↦ by
    rw [one_mul] at hx_hi
    have hβ1 : 1 < β := by linarith
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    rw [canonicalPowerLawWeights_tail_card hβ1 hn1 hx1 hx_hi]
    have h3β : 0 < 3 - β := sub_pos.mpr hβ3
    have hn_ge : (2 : ℝ) ^ (2 / (3 - β)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have hpow_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ ((3 - β) / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hn_ge (by positivity : 0 ≤ (3 - β) / 2)
      rw [← Real.rpow_mul (by norm_num),
        show 2 / (3 - β) * ((3 - β) / 2) = 1 by field_simp [h3β.ne'], Real.rpow_one] at h1
      exact h1
    have hnx_ge2 : (2 : ℝ) ≤ (n : ℝ) * x ^ (1 - β) := by
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      have h1 : (Real.sqrt (n : ℝ)) ^ (1 - β) ≤ x ^ (1 - β) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hx_hi (by linarith)
      have h2 : (n : ℝ) * (Real.sqrt (n : ℝ)) ^ (1 - β) = (n : ℝ) ^ ((3 - β) / 2) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_one_add' hn_pos.le (by linarith : (1 : ℝ) + 1 / 2 * (1 - β) ≠ 0)]
        congr 1; ring
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hfl : (n : ℝ) * x ^ (1 - β) - 1 < (⌊(n : ℝ) * x ^ (1 - β)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    linarith
  tail_upper := fun n hn x hx1 ↦
    canonicalPowerLawWeights_tail_upper (by linarith) ((le_max_left _ _).trans hn) hx1

/-- Weight formula for `canonicalPowerLawWeights`. -/
theorem canonicalPowerLawWeights_weight {β : ℝ} (hβ : 1 < β) (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (canonicalPowerLawWeights hβ n hn).weight i = canonicalWeightFn β n i := by
  simp only [canonicalPowerLawWeights]

/-- Weight formula for `canonicalPowerLawFamily`. -/
theorem canonicalPowerLawFamily_weight {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3)
    (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    ((canonicalPowerLawFamily hβ2 hβ3).weights n hn).weight i = canonicalWeightFn β n i := by
  simp only [canonicalPowerLawFamily, canonicalPowerLawWeights]

/-- Public unconditional non-vacuity theorem: for every $\beta \in [2, 3)$, the standing
hypotheses of `PowerLawSequenceFamily β` (valid Chung–Lu weights $\max_i w_i^2 \le W$,
non-decreasing ordering, and exact $\Theta(n x^{1-\beta})$ power-law tail bounds on
$[1, \sqrt{n}]$) are jointly inhabited by `canonicalPowerLawFamily`. -/
theorem canonicalPowerLaw_nonvacuity {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3) :
    Nonempty (PowerLawSequenceFamily β) :=
  ⟨canonicalPowerLawFamily hβ2 hβ3⟩

end CanonicalPowerLaw

end Papers.arxiv_2608_19538
