module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Sezer, Shanukie Vithana, Sara
   Hastings-Simon, Souren Iwazian, "A Static Mean Field Game for Optimal Renewable Energy
   Investment", arXiv:2607.03976, https://arxiv.org/abs/2607.03976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03976.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sequences

/-!
# Finite-Player $\varepsilon_N$-Nash Limit to Mean Field Game Solutions

This module formalizes the $N$-player total capacity constraint, single-agent action replacement,
$\varepsilon_N$-Nash equilibrium (`IsEpsNashAt`, `IsEpsNashSequence`), compactness of the feasible
probability-distribution space (`isCompact_feasibleProbDist`), and Theorem 1
(`isMFGSolution_of_tendsto_isEpsNash` and `exists_tendsto_isMFGSolution_of_isEpsNash`) from
Section 2.1 and Appendix A.1 of Sezer, Vithana, Hastings-Simon, and Iwazian (`arXiv:2607.03976`),
using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_03976.agentCap`, `sum_agentCap_eq_sum_tildeMu`, `sum_agentCap_mem_Icc`:
  per-agent scaled capacity $C_p = c_p / N$ and total capacity constraint
  (`eq:Total_capacity_constraint`).
- `Papers.arxiv_2607_03976.replaceDist`, `norm_replaceDist_sub_empiricalDist_le`,
  `tendsto_replaceDist`, `tildeMu_replaceDist_apply`: unilateral deviation distribution
  $\mu_N^p[b]$, $O(1/N)$ convergence stability, and exact update formula for $\tilde{\mu}$.
- `Papers.arxiv_2607_03976.IsEpsNashAt`, `IsEpsNashSequence`: $\varepsilon_N$-Nash equilibrium
  (`def:epsilon_N-Nash`).
- `Papers.arxiv_2607_03976.isClosed_isProbDist`, `isClosed_isFeasibleDensity`,
  `isCompact_feasibleProbDist`: topological closedness and compactness of feasible distributions.
- `Papers.arxiv_2607_03976.isMFGSolution_of_tendsto_isEpsNash`,
  `exists_tendsto_isMFGSolution_of_isEpsNash`: Theorem 1 (`thm:epsilon_N-Nash`), proved rigorously
  from `∀ i, 0 ≤ cap i` and direct limit passage on unsaturated sites / downward capacity shifts
  (avoiding the paper's flawed fixed-$N$ $\delta$-neighborhood estimate).
- `Papers.arxiv_2607_03976.exists_isEpsNashSequence_witness`: concrete non-vacuity witness on
  $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$.

## Source correspondence

- `StaticMFG.tex:275-282`: `agentCap`,
  `sum_agentCap_eq_sum_tildeMu`, `sum_agentCap_mem_Icc`.
- `StaticMFG.tex:334-339`: `replaceDist`, `IsEpsNashAt`,
  `IsEpsNashSequence`.
- `StaticMFG.tex:342-345` and `StaticMFG.tex:1562-1636`
  (Appendix A.1): `isMFGSolution_of_tendsto_isEpsNash`, `exists_tendsto_isMFGSolution_of_isEpsNash`.

## Formalization Notes

In `StaticMFG.tex:1579-1584`, the proof of Theorem 1 defines $\delta = \min(\tilde{c},
(\tilde{C} - \tilde{c})/k)$ and $A_N = \{x : \tilde{\mu}_N(x) \ge C_{\max} - \delta / N\}$, and
claims that $y \notin A_{N_m}$ ensures feasibility of $\mu_{N_m}^i[c', y]$ for all $c'$. Since
$\delta$ can be strictly smaller than $c'$, $y \notin A_{N_m}$ alone does not prevent
$\tilde{\mu}_{N_m}(y) + c' / N_m > C_{\max}$. Here we prove Theorem 1 cleanly under
`∀ i, 0 ≤ cap i` using direct convergence $\tilde{\mu}_{N_m}(y) + c' / N_m \to \tilde{\mu}(y)
< C_{\max}$ for unsaturated target sites and exact cancellation $(c' - c) / N_m \le 0$ for
$c' < c$ at the same site.
-/

public section

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_03976

variable {ιC ιX Ω : Type*}

section TotalCapacity

/-- Per-agent scaled capacity investment $C_p = c(a_p) / N$ in an $N$-player profile. -/
noncomputable def agentCap (cap : ιC → ℝ) {N : ℕ} (a : Fin N → ιC × ιX) (p : Fin N) : ℝ :=
  cap (a p).1 / (N : ℝ)

lemma agentCap_def (cap : ιC → ℝ) {N : ℕ} (a : Fin N → ιC × ιX) :
    agentCap cap a = fun p ↦ cap (a p).1 / (N : ℝ) := by rfl

@[simp]
lemma agentCap_apply (cap : ιC → ℝ) {N : ℕ} (a : Fin N → ιC × ιX) (p : Fin N) :
    agentCap cap a p = cap (a p).1 / (N : ℝ) := by rfl

/-- Total invested capacity across all $N$ players equals the aggregate site-capacity sum
$\sum_x \tilde{\mu}^N(x)$. -/
theorem sum_agentCap_eq_sum_tildeMu [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    {N : ℕ} (cap : ιC → ℝ) (a : Fin N → ιC × ιX) :
    ∑ p : Fin N, agentCap cap a p = ∑ x : ιX, tildeMu cap (empiricalDist a) x := by
  classical
  simp only [agentCap_apply, tildeMu_empiricalDist_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.mul_sum]
  have hsum : (∑ x : ιX, if (a q).2 = x then (1 : ℝ) else 0) = 1 := by
    simp
  rw [hsum, mul_one]

/-- Total capacity constraint (`eq:Total_capacity_constraint`): if $N \ge 1$ and each discrete
action capacity lies in $[\tilde{c}, \tilde{C}]$, then $\sum_{p=1}^N C_p \in [\tilde{c},
\tilde{C}]$. -/
theorem sum_agentCap_mem_Icc {N : ℕ} (hN : 0 < N) {cap : ιC → ℝ} {cMin cMaxCap : ℝ}
    (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap) (a : Fin N → ιC × ιX) :
    ∑ p : Fin N, agentCap cap a p ∈ Set.Icc cMin cMaxCap := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  simp only [Set.mem_Icc, agentCap_apply]
  constructor
  · calc cMin = (N : ℝ) * (cMin / (N : ℝ)) := by field_simp [hN0]
      _ = ∑ _p : Fin N, cMin / (N : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p : Fin N, cap (a p).1 / (N : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ div_le_div_of_nonneg_right (hcap (a p).1).1 hNnonneg
  · calc ∑ p : Fin N, cap (a p).1 / (N : ℝ)
        ≤ ∑ _p : Fin N, cMaxCap / (N : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ div_le_div_of_nonneg_right (hcap (a p).1).2 hNnonneg
      _ = (N : ℝ) * (cMaxCap / (N : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = cMaxCap := by field_simp [hN0]

end TotalCapacity

section ActionReplacement

/-- Empirical distribution $\mu_N^p[b]$ obtained by replacing agent $p$'s action with $b$. -/
noncomputable def replaceDist [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) (p : Fin N) (b : ιC × ιX) : ιC × ιX → ℝ :=
  empiricalDist (Function.update a p b)

lemma replaceDist_def [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) (p : Fin N) (b : ιC × ιX) :
    replaceDist a p b = empiricalDist (Function.update a p b) := by rfl

lemma replaceDist_apply [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) (p : Fin N) (b q : ιC × ιX) :
    replaceDist a p b q = empiricalDist (Function.update a p b) q := by rfl

@[simp]
lemma replaceDist_self [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) (p : Fin N) :
    replaceDist a p (a p) = empiricalDist a := by
  rw [replaceDist_def, Function.update_eq_self]

theorem isProbDist_replaceDist [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    {N : ℕ} (a : Fin N → ιC × ιX) (p : Fin N) (b : ιC × ιX) :
    IsProbDist (replaceDist a p b) := by
  rw [replaceDist_def]
  exact isProbDist_empiricalDist p.pos (Function.update a p b)

private lemma empiricalDist_eq_inv_mul_sum_ite [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) (q : ιC × ιX) :
    empiricalDist a q = (N : ℝ)⁻¹ * ∑ r : Fin N, if a r = q then (1 : ℝ) else 0 := by
  rw [empiricalDist_apply]
  congr 1
  rw [← Finset.sum_filter (p := fun r : Fin N ↦ a r = q)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact coordinatewise difference $\mu_N^p[b](q) - \mu^N(q)$. -/
theorem replaceDist_sub_empiricalDist [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) (p : Fin N) (b q : ιC × ιX) :
    replaceDist a p b q - empiricalDist a q =
      (N : ℝ)⁻¹ * ((if b = q then (1 : ℝ) else 0) - (if a p = q then 1 else 0)) := by
  rw [replaceDist_apply, empiricalDist_eq_inv_mul_sum_ite, empiricalDist_eq_inv_mul_sum_ite]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  rw [← Finset.add_sum_erase Finset.univ (fun r : Fin N ↦ if a r = q then (1 : ℝ) else 0)
    (Finset.mem_univ p)]
  rw [Function.update_self]
  have hrest : (∑ r ∈ Finset.univ.erase p,
      if Function.update a p b r = q then (1 : ℝ) else 0) =
      ∑ r ∈ Finset.univ.erase p, if a r = q then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [hrest]
  ring

/-- Uniform $1/N$ perturbation bound $|\mu_N^p[b](q) - \mu^N(q)| \le N^{-1}$. -/
theorem norm_replaceDist_sub_empiricalDist_le [DecidableEq ιC] [DecidableEq ιX] {N : ℕ}
    (a : Fin N → ιC × ιX) (p : Fin N) (b q : ιC × ιX) :
    |replaceDist a p b q - empiricalDist a q| ≤ (N : ℝ)⁻¹ := by
  rw [replaceDist_sub_empiricalDist, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  refine mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  split_ifs <;> norm_num

/-- Replacing one player's action along a convergent subsequence of empirical distributions does not
change the limit distribution. -/
theorem tendsto_replaceDist [DecidableEq ιC] [DecidableEq ιX]
    {a : ∀ N, Fin N → ιC × ιX} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {μ : ιC × ιX → ℝ} (hlim : Tendsto (fun m ↦ empiricalDist (a (φ m))) atTop (𝓝 μ))
    (p : ∀ m, Fin (φ m)) (b : ιC × ιX) :
    Tendsto (fun m ↦ replaceDist (a (φ m)) (p m) b) atTop (𝓝 μ) := by
  rw [tendsto_pi_nhds]
  intro q
  have hq : Tendsto (fun m ↦ empiricalDist (a (φ m)) q) atTop (𝓝 (μ q)) :=
    (tendsto_pi_nhds.mp hlim) q
  have hinv : Tendsto (fun m ↦ ((φ m : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hneg : Tendsto (fun m ↦ -((φ m : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using hinv.neg
  have hdiff : Tendsto (fun m ↦ replaceDist (a (φ m)) (p m) b q -
      empiricalDist (a (φ m)) q) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hinv ?_ ?_
    · intro m
      exact (abs_le.mp (norm_replaceDist_sub_empiricalDist_le (a (φ m)) (p m) b q)).1
    · intro m
      exact (abs_le.mp (norm_replaceDist_sub_empiricalDist_le (a (φ m)) (p m) b q)).2
  have hsum := hdiff.add hq
  rw [zero_add] at hsum
  simpa only [sub_add_cancel] using hsum

/-- Exact update formula for the site aggregate capacity $\tilde{\mu}_N^p[b](y)$ upon replacing
player $p$'s action with $b$. -/
theorem tildeMu_replaceDist_apply [Fintype ιC] [DecidableEq ιC] [DecidableEq ιX]
    {N : ℕ} (cap : ιC → ℝ) (a : Fin N → ιC × ιX) (p : Fin N) (b : ιC × ιX) (y : ιX) :
    tildeMu cap (replaceDist a p b) y =
      tildeMu cap (empiricalDist a) y +
        (if b.2 = y then cap b.1 / (N : ℝ) else 0) -
        (if (a p).2 = y then cap (a p).1 / (N : ℝ) else 0) := by
  rw [replaceDist_def, tildeMu_empiricalDist_eq, tildeMu_empiricalDist_eq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  rw [← Finset.add_sum_erase Finset.univ
    (fun q : Fin N ↦ (cap (a q).1 / (N : ℝ)) * (if (a q).2 = y then 1 else 0))
    (Finset.mem_univ p)]
  rw [Function.update_self]
  have hrest : (∑ q ∈ Finset.univ.erase p,
      (cap (Function.update a p b q).1 / (N : ℝ)) *
        (if (Function.update a p b q).2 = y then 1 else 0)) =
      ∑ q ∈ Finset.univ.erase p,
        (cap (a q).1 / (N : ℝ)) * (if (a q).2 = y then 1 else 0) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hrest]
  by_cases hb : b.2 = y <;> by_cases ha : (a p).2 = y <;> simp [hb, ha] <;> ring

/-- **$\varepsilon$-Nash equilibrium at finite $N$** (`StaticMFG.tex:336-339`): $\mu^N$ is
feasible and no player $p$ can gain more than
$\varepsilon$ by deviating to a feasible action $b$. -/
noncomputable def IsEpsNashAt [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ)
    (lam sig cMax eps : ℝ) {N : ℕ} (a : Fin N → ιC × ιX) : Prop :=
  IsFeasibleDensity cap cMax (empiricalDist a) ∧
    ∀ p : Fin N, ∀ b : ιC × ιX,
      IsFeasibleDensity cap cMax (replaceDist a p b) →
        payoffF P W cap lam sig (a p) (empiricalDist a) ≥
          payoffF P W cap lam sig b (replaceDist a p b) - eps

lemma isEpsNashAt_def [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ)
    (lam sig cMax eps : ℝ) {N : ℕ} (a : Fin N → ιC × ιX) :
    IsEpsNashAt P W cap lam sig cMax eps a =
      (IsFeasibleDensity cap cMax (empiricalDist a) ∧
        ∀ p : Fin N, ∀ b : ιC × ιX,
          IsFeasibleDensity cap cMax (replaceDist a p b) →
            payoffF P W cap lam sig (a p) (empiricalDist a) ≥
              payoffF P W cap lam sig b (replaceDist a p b) - eps) := by rfl

lemma isEpsNashAt_iff [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) {W : ιX → Ω → ℝ} {cap : ιC → ℝ}
    {lam sig cMax eps : ℝ} {N : ℕ} {a : Fin N → ιC × ιX} :
    IsEpsNashAt P W cap lam sig cMax eps a ↔
      IsFeasibleDensity cap cMax (empiricalDist a) ∧
        ∀ p : Fin N, ∀ b : ιC × ιX,
          IsFeasibleDensity cap cMax (replaceDist a p b) →
            payoffF P W cap lam sig (a p) (empiricalDist a) ≥
              payoffF P W cap lam sig b (replaceDist a p b) - eps := Iff.rfl

/-- Sequence $(a^N)_{N \ge 1}$ forming an $\varepsilon_N$-Nash equilibrium at every population
size $N \ge 1$. -/
noncomputable def IsEpsNashSequence [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ)
    (lam sig cMax : ℝ) (eps : ℕ → ℝ) (a : ∀ N, Fin N → ιC × ιX) : Prop :=
  ∀ N, 1 ≤ N → IsEpsNashAt P W cap lam sig cMax (eps N) (a N)

lemma isEpsNashSequence_def [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ)
    (lam sig cMax : ℝ) (eps : ℕ → ℝ) (a : ∀ N, Fin N → ιC × ιX) :
    IsEpsNashSequence P W cap lam sig cMax eps a =
      (∀ N, 1 ≤ N → IsEpsNashAt P W cap lam sig cMax (eps N) (a N)) := by rfl

lemma isEpsNashSequence_iff [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) {W : ιX → Ω → ℝ} {cap : ιC → ℝ}
    {lam sig cMax : ℝ} {eps : ℕ → ℝ} {a : ∀ N, Fin N → ιC × ιX} :
    IsEpsNashSequence P W cap lam sig cMax eps a ↔
      ∀ N, 1 ≤ N → IsEpsNashAt P W cap lam sig cMax (eps N) (a N) := Iff.rfl

end ActionReplacement

section NashLimit

/-- The set of finite probability distributions on `X` is closed in `X → ℝ`. -/
theorem isClosed_isProbDist {X : Type*} [Fintype X] :
    IsClosed {μ : X → ℝ | IsProbDist μ} := by
  classical
  have heq : {μ : X → ℝ | IsProbDist μ} =
      (⋂ q : X, (fun μ : X → ℝ ↦ μ q) ⁻¹' Set.Ici 0) ∩
        ((fun μ : X → ℝ ↦ ∑ q : X, μ q) ⁻¹' {1}) := by
    ext μ
    simp [isProbDist_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun q ↦ isClosed_Ici.preimage (continuous_apply q)) ?_
  refine isClosed_singleton.preimage ?_
  suffices ∀ s : Finset X, Continuous fun μ : X → ℝ ↦ ∑ q ∈ s, μ q from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert q s hq ih =>
    have hadd : (fun μ : X → ℝ ↦ ∑ r ∈ insert q s, μ r) =
        fun μ : X → ℝ ↦ μ q + ∑ r ∈ s, μ r := by
      ext μ
      exact Finset.sum_insert hq
    rw [hadd]
    exact (continuous_apply q).add ih

/-- The set of density-feasible functions on `ιC × ιX` is closed in `ιC × ιX → ℝ`. -/
theorem isClosed_isFeasibleDensity [Fintype ιC] (cap : ιC → ℝ) (cMax : ℝ) :
    IsClosed {μ : ιC × ιX → ℝ | IsFeasibleDensity cap cMax μ} := by
  have heq : {μ : ιC × ιX → ℝ | IsFeasibleDensity cap cMax μ} =
      ⋂ x : ιX, (fun μ : ιC × ιX → ℝ ↦ tildeMu cap μ x) ⁻¹' Set.Iic cMax := by
    ext μ
    simp [isFeasibleDensity_iff]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_Iic.preimage ?_
  exact (continuous_apply x).comp (continuous_tildeMu cap)

/-- The set of feasible probability distributions `{μ | IsProbDist μ ∧ IsFeasibleDensity cap cMax
μ}` is compact in `ιC × ιX → ℝ`. -/
theorem isCompact_feasibleProbDist [Fintype ιC] [Fintype ιX]
    (cap : ιC → ℝ) (cMax : ℝ) :
    IsCompact {μ : ιC × ιX → ℝ | IsProbDist μ ∧ IsFeasibleDensity cap cMax μ} := by
  have hbox : IsCompact {μ : ιC × ιX → ℝ | ∀ q : ιC × ιX, μ q ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hsub : {μ : ιC × ιX → ℝ | IsProbDist μ ∧ IsFeasibleDensity cap cMax μ} ⊆
      {μ : ιC × ιX → ℝ | ∀ q : ιC × ιX, μ q ∈ Set.Icc (0 : ℝ) 1} :=
    fun _ h q ↦ h.1.mem_Icc q
  have hclosed : IsClosed {μ : ιC × ιX → ℝ | IsProbDist μ ∧ IsFeasibleDensity cap cMax μ} :=
    isClosed_isProbDist.inter (isClosed_isFeasibleDensity cap cMax)
  exact hbox.of_isClosed_subset hclosed hsub

private lemma exists_agent_eq_of_pos [DecidableEq ιC] [DecidableEq ιX]
    {a : ∀ N, Fin N → ιC × ιX} {φ : ℕ → ℕ} {μ : ιC × ιX → ℝ}
    (hlim : Tendsto (fun m ↦ empiricalDist (a (φ m))) atTop (𝓝 μ))
    {i : ιC} {x : ιX} (hpos : 0 < μ (i, x)) :
    ∀ᶠ m in atTop, ∃ p : Fin (φ m), a (φ m) p = (i, x) := by
  have hq : Tendsto (fun m ↦ empiricalDist (a (φ m)) (i, x)) atTop (𝓝 (μ (i, x))) :=
    (tendsto_pi_nhds.mp hlim) (i, x)
  filter_upwards [hq.eventually (lt_mem_nhds hpos)] with m hm
  rw [empiricalDist_apply] at hm
  have hcard : 0 < (Finset.univ.filter fun q : Fin (φ m) ↦ a (φ m) q = (i, x)).card := by
    by_contra! hzero
    have hc0 : (Finset.univ.filter fun q : Fin (φ m) ↦ a (φ m) q = (i, x)).card = 0 :=
      Nat.eq_zero_of_le_zero hzero
    simp [hc0] at hm
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

private lemma isFeasibleDensity_replaceDist_of_bound [Fintype ιC] [DecidableEq ιC] [DecidableEq ιX]
    {cap : ιC → ℝ} (hcap : ∀ k, 0 ≤ cap k) {cMax : ℝ} {N : ℕ} {a : Fin N → ιC × ιX}
    (hfeas : IsFeasibleDensity cap cMax (empiricalDist a)) {p : Fin N} {i j : ιC} {x y : ιX}
    (hap : a p = (i, x)) (hbound : tildeMu cap (empiricalDist a) y + cap j / (N : ℝ) ≤ cMax) :
    IsFeasibleDensity cap cMax (replaceDist a p (j, y)) := by
  rw [isFeasibleDensity_iff] at hfeas ⊢
  intro z
  rw [tildeMu_replaceDist_apply, hap]
  dsimp only
  by_cases hzy : y = z
  · subst hzy
    simp only [↓reduceIte]
    have hnonneg : 0 ≤ (if x = y then cap i / (N : ℝ) else 0) := by
      split_ifs
      · exact div_nonneg (hcap i) (Nat.cast_nonneg N)
      · exact le_rfl
    linarith [hbound]
  · simp only [hzy, ↓reduceIte, add_zero]
    have hnonneg : 0 ≤ (if x = z then cap i / (N : ℝ) else 0) := by
      split_ifs
      · exact div_nonneg (hcap i) (Nat.cast_nonneg N)
      · exact le_rfl
    linarith [hfeas z]

private lemma isFeasibleDensity_replaceDist_same_site [Fintype ιC] [DecidableEq ιC]
    [DecidableEq ιX] {cap : ιC → ℝ} {cMax : ℝ} {N : ℕ} {a : Fin N → ιC × ιX}
    (hfeas : IsFeasibleDensity cap cMax (empiricalDist a)) {p : Fin N} {i j : ιC} {x : ιX}
    (hap : a p = (i, x)) (hji : cap j ≤ cap i) :
    IsFeasibleDensity cap cMax (replaceDist a p (j, x)) := by
  rw [isFeasibleDensity_iff] at hfeas ⊢
  intro z
  rw [tildeMu_replaceDist_apply, hap]
  by_cases hzx : x = z
  · subst hzx
    simp only [↓reduceIte]
    have hle : cap j / (N : ℝ) ≤ cap i / (N : ℝ) :=
      div_le_div_of_nonneg_right hji (Nat.cast_nonneg N)
    linarith [hfeas x]
  · simp only [hzx, ↓reduceIte, add_zero, sub_zero]
    exact hfeas z

private lemma payoffF_le_of_tendsto_lt [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ}
    {eps : ℕ → ℝ} {a : ∀ N, Fin N → ιC × ιX} {φ : ℕ → ℕ} {μ : ιC × ιX → ℝ}
    (hcap : ∀ k, 0 ≤ cap k) (heps : Tendsto eps atTop (𝓝 0))
    (hNash : IsEpsNashSequence P W cap lam sig cMax eps a)
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun m ↦ empiricalDist (a (φ m))) atTop (𝓝 μ))
    {i j : ιC} {x y : ιX} (hpos : 0 < μ (i, x)) (hy : tildeMu cap μ y < cMax) :
    payoffF P W cap lam sig (j, y) μ ≤ payoffF P W cap lam sig (i, x) μ := by
  have hex := exists_agent_eq_of_pos hlim hpos
  have hty : Tendsto (fun m ↦ tildeMu cap (empiricalDist (a (φ m))) y) atTop
      (𝓝 (tildeMu cap μ y)) :=
    ((continuous_apply y).comp (continuous_tildeMu cap)).continuousAt.tendsto.comp hlim
  have hcapj : Tendsto (fun m ↦ cap j / ((φ m : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m ↦ ((φ m : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hsum_t : Tendsto (fun m ↦ tildeMu cap (empiricalDist (a (φ m))) y +
      cap j / ((φ m : ℕ) : ℝ)) atTop (𝓝 (tildeMu cap μ y)) := by
    simpa only [add_zero] using hty.add hcapj
  have hbound_ev : ∀ᶠ m in atTop,
      tildeMu cap (empiricalDist (a (φ m))) y + cap j / ((φ m : ℕ) : ℝ) ≤ cMax :=
    (hsum_t.eventually (gt_mem_nhds hy)).mono fun _ hm ↦ hm.le
  have hge1_ev : ∀ᶠ m in atTop, 1 ≤ φ m :=
    (eventually_ge_atTop 1).mono fun m hm ↦ le_trans hm (hφ.id_le m)
  obtain ⟨M, hM⟩ := ((hex.and hbound_ev).and hge1_ev).exists_forall_of_atTop
  let ψ : ℕ → ℕ := fun m ↦ φ (m + M)
  have hψ : StrictMono ψ := fun m n hmn ↦ hφ (Nat.add_lt_add_right hmn M)
  have hlim_ψ : Tendsto (fun m ↦ empiricalDist (a (ψ m))) atTop (𝓝 μ) :=
    hlim.comp (tendsto_add_atTop_nat M)
  let p : ∀ m, Fin (ψ m) := fun m ↦ Classical.choose (hM (m + M) (Nat.le_add_left M m)).1.1
  have hp_eq : ∀ m, a (ψ m) (p m) = (i, x) :=
    fun m ↦ Classical.choose_spec (hM (m + M) (Nat.le_add_left M m)).1.1
  have hrepl_lim : Tendsto (fun m ↦ replaceDist (a (ψ m)) (p m) (j, y)) atTop (𝓝 μ) :=
    tendsto_replaceDist hψ hlim_ψ p (j, y)
  have hineq : ∀ m, payoffF P W cap lam sig (j, y) (replaceDist (a (ψ m)) (p m) (j, y)) -
      eps (ψ m) ≤ payoffF P W cap lam sig (i, x) (empiricalDist (a (ψ m))) := by
    intro m
    have hm := hM (m + M) (Nat.le_add_left M m)
    have hN := hNash (ψ m) hm.2
    have hfeas_repl := isFeasibleDensity_replaceDist_of_bound hcap hN.1 (hp_eq m) hm.1.2
    have hpay := hN.2 (p m) (j, y) hfeas_repl
    rw [hp_eq m] at hpay
    exact hpay
  have hlhs : Tendsto (fun m ↦ payoffF P W cap lam sig (j, y)
      (replaceDist (a (ψ m)) (p m) (j, y)) - eps (ψ m)) atTop
      (𝓝 (payoffF P W cap lam sig (j, y) μ)) := by
    have hp1 : Tendsto (fun m ↦ payoffF P W cap lam sig (j, y)
        (replaceDist (a (ψ m)) (p m) (j, y))) atTop
        (𝓝 (payoffF P W cap lam sig (j, y) μ)) :=
      (continuous_payoffF P W cap lam sig (j, y)).continuousAt.tendsto.comp hrepl_lim
    have hp2 : Tendsto (fun m ↦ eps (ψ m)) atTop (𝓝 0) := heps.comp hψ.tendsto_atTop
    simpa only [sub_zero] using hp1.sub hp2
  have hrhs : Tendsto (fun m ↦ payoffF P W cap lam sig (i, x) (empiricalDist (a (ψ m)))) atTop
      (𝓝 (payoffF P W cap lam sig (i, x) μ)) :=
    (continuous_payoffF P W cap lam sig (i, x)).continuousAt.tendsto.comp hlim_ψ
  exact le_of_tendsto_of_tendsto' hlhs hrhs hineq

private lemma payoffF_le_of_tendsto_same_site [Fintype ιC] [Fintype ιX] [DecidableEq ιC]
    [DecidableEq ιX] [MeasurableSpace Ω] {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ}
    {lam sig cMax : ℝ} {eps : ℕ → ℝ} {a : ∀ N, Fin N → ιC × ιX} {φ : ℕ → ℕ} {μ : ιC × ιX → ℝ}
    (heps : Tendsto eps atTop (𝓝 0))
    (hNash : IsEpsNashSequence P W cap lam sig cMax eps a)
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun m ↦ empiricalDist (a (φ m))) atTop (𝓝 μ))
    {i j : ιC} {x : ιX} (hpos : 0 < μ (i, x)) (hji : cap j ≤ cap i) :
    payoffF P W cap lam sig (j, x) μ ≤ payoffF P W cap lam sig (i, x) μ := by
  have hex := exists_agent_eq_of_pos hlim hpos
  have hge1_ev : ∀ᶠ m in atTop, 1 ≤ φ m :=
    (eventually_ge_atTop 1).mono fun m hm ↦ le_trans hm (hφ.id_le m)
  obtain ⟨M, hM⟩ := (hex.and hge1_ev).exists_forall_of_atTop
  let ψ : ℕ → ℕ := fun m ↦ φ (m + M)
  have hψ : StrictMono ψ := fun m n hmn ↦ hφ (Nat.add_lt_add_right hmn M)
  have hlim_ψ : Tendsto (fun m ↦ empiricalDist (a (ψ m))) atTop (𝓝 μ) :=
    hlim.comp (tendsto_add_atTop_nat M)
  let p : ∀ m, Fin (ψ m) := fun m ↦ Classical.choose (hM (m + M) (Nat.le_add_left M m)).1
  have hp_eq : ∀ m, a (ψ m) (p m) = (i, x) :=
    fun m ↦ Classical.choose_spec (hM (m + M) (Nat.le_add_left M m)).1
  have hrepl_lim : Tendsto (fun m ↦ replaceDist (a (ψ m)) (p m) (j, x)) atTop (𝓝 μ) :=
    tendsto_replaceDist hψ hlim_ψ p (j, x)
  have hineq : ∀ m, payoffF P W cap lam sig (j, x) (replaceDist (a (ψ m)) (p m) (j, x)) -
      eps (ψ m) ≤ payoffF P W cap lam sig (i, x) (empiricalDist (a (ψ m))) := by
    intro m
    have hm := hM (m + M) (Nat.le_add_left M m)
    have hN := hNash (ψ m) hm.2
    have hfeas_repl := isFeasibleDensity_replaceDist_same_site hN.1 (hp_eq m) hji
    have hpay := hN.2 (p m) (j, x) hfeas_repl
    rw [hp_eq m] at hpay
    exact hpay
  have hlhs : Tendsto (fun m ↦ payoffF P W cap lam sig (j, x)
      (replaceDist (a (ψ m)) (p m) (j, x)) - eps (ψ m)) atTop
      (𝓝 (payoffF P W cap lam sig (j, x) μ)) := by
    have hp1 : Tendsto (fun m ↦ payoffF P W cap lam sig (j, x)
        (replaceDist (a (ψ m)) (p m) (j, x))) atTop
        (𝓝 (payoffF P W cap lam sig (j, x) μ)) :=
      (continuous_payoffF P W cap lam sig (j, x)).continuousAt.tendsto.comp hrepl_lim
    have hp2 : Tendsto (fun m ↦ eps (ψ m)) atTop (𝓝 0) := heps.comp hψ.tendsto_atTop
    simpa only [sub_zero] using hp1.sub hp2
  have hrhs : Tendsto (fun m ↦ payoffF P W cap lam sig (i, x) (empiricalDist (a (ψ m)))) atTop
      (𝓝 (payoffF P W cap lam sig (i, x) μ)) :=
    (continuous_payoffF P W cap lam sig (i, x)).continuousAt.tendsto.comp hlim_ψ
  exact le_of_tendsto_of_tendsto' hlhs hrhs hineq

/-- **Theorem 1 (Limit of $\varepsilon_N$-Nash Equilibria)** (`StaticMFG.tex:342-345`): any
subsequential limit $\mu$ of a sequence of
$\varepsilon_N$-Nash empirical distributions with $\varepsilon_N \to 0$ and nonnegative action
capacities is an MFG solution. -/
theorem isMFGSolution_of_tendsto_isEpsNash
    [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ}
    {eps : ℕ → ℝ} {a : ∀ N, Fin N → ιC × ιX} {φ : ℕ → ℕ} {μ : ιC × ιX → ℝ}
    (hcap : ∀ i, 0 ≤ cap i)
    (heps : Tendsto eps atTop (𝓝 0))
    (hNash : IsEpsNashSequence P W cap lam sig cMax eps a)
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun m ↦ empiricalDist (a (φ m))) atTop (𝓝 μ)) :
    IsMFGSolution P W cap lam sig cMax μ := by
  rw [isMFGSolution_iff]
  have hprob : IsProbDist μ := by
    refine isClosed_isProbDist.mem_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact isProbDist_empiricalDist (lt_of_lt_of_le Nat.zero_lt_one (le_trans hm (hφ.id_le m))) _
  have hfeas : IsFeasibleDensity cap cMax μ := by
    refine (isClosed_isFeasibleDensity cap cMax).mem_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (hNash (φ m) (le_trans hm (hφ.id_le m))).1
  refine ⟨hprob, (isFeasibleDensity_iff.mp hfeas), ?_, ?_⟩
  · intro x _ i hpos
    refine ⟨fun j y hy ↦ ?_, fun j hji ↦ ?_⟩
    · exact payoffF_le_of_tendsto_lt hcap heps hNash hφ hlim hpos hy
    · exact payoffF_le_of_tendsto_same_site heps hNash hφ hlim hpos hji.le
  · intro x _ i hpos j y hy
    exact payoffF_le_of_tendsto_lt hcap heps hNash hφ hlim hpos hy

/-- **Existence of an MFG limit from an $\varepsilon_N$-Nash sequence** (`StaticMFG.tex:1568-1575`):
by compactness of the feasible probability distributions in $\mathbb{R}^{\mathbb{C} \times
\mathbb{X}}$, every $\varepsilon_N$-Nash sequence with $\varepsilon_N \to 0$ admits a
subsequential limit that is an MFG solution. -/
theorem exists_tendsto_isMFGSolution_of_isEpsNash
    [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ}
    {eps : ℕ → ℝ} {a : ∀ N, Fin N → ιC × ιX}
    (hcap : ∀ i, 0 ≤ cap i)
    (heps : Tendsto eps atTop (𝓝 0))
    (hNash : IsEpsNashSequence P W cap lam sig cMax eps a) :
    ∃ (μ : ιC × ιX → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun m ↦ empiricalDist (a (φ m))) atTop (𝓝 μ) ∧
      IsMFGSolution P W cap lam sig cMax μ := by
  have hmem : ∀ m : ℕ, empiricalDist (a (m + 1)) ∈
      {ν : ιC × ιX → ℝ | IsProbDist ν ∧ IsFeasibleDensity cap cMax ν} := by
    intro m
    exact ⟨isProbDist_empiricalDist (Nat.succ_pos m) _, (hNash (m + 1) (Nat.le_add_left 1 m)).1⟩
  obtain ⟨μ, -, ψ, hψ, hlim⟩ :=
    (isCompact_feasibleProbDist cap cMax).tendsto_subseq hmem
  let φ : ℕ → ℕ := fun m ↦ ψ m + 1
  have hφ : StrictMono φ := fun m n hmn ↦ Nat.add_lt_add_right (hψ hmn) 1
  have hlim' : Tendsto (fun m ↦ empiricalDist (a (φ m))) atTop (𝓝 μ) := hlim
  exact ⟨μ, φ, hφ, hlim', isMFGSolution_of_tendsto_isEpsNash hcap heps hNash hφ hlim'⟩

end NashLimit

section Witness

/-- Non-vacuity witness: there exists a nontrivial two-capacity, two-site instance with strictly
positive capacities and tolerances admitting an $\varepsilon_N$-Nash sequence and a convergent MFG
limit. -/
theorem exists_isEpsNashSequence_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Fin 2 → Ω → ℝ)
      (cap : Fin 2 → ℝ) (lam sig cMax : ℝ) (eps : ℕ → ℝ)
      (a : ∀ N, Fin N → Fin 2 × Fin 2),
      IsProbabilityMeasure P ∧
      (∀ i, 0 < cap i) ∧
      (∀ N, 0 < eps N) ∧
      Tendsto eps atTop (𝓝 0) ∧
      IsEpsNashSequence P W cap lam sig cMax eps a ∧
      (∃ (μ : Fin 2 × Fin 2 → ℝ) (φ : ℕ → ℕ),
        StrictMono φ ∧
        Tendsto (fun m ↦ empiricalDist (a (φ m))) atTop (𝓝 μ) ∧
        IsMFGSolution P W cap lam sig cMax μ) := by
  let mΩ : MeasurableSpace Unit := inferInstance
  let P : Measure Unit := Measure.dirac ()
  let W : Fin 2 → Unit → ℝ := fun x _ ↦ if x = 0 then 2 else 1
  let cap : Fin 2 → ℝ := fun i ↦ (i : ℝ) + 1
  let eps : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1)⁻¹
  let a : ∀ N, Fin N → Fin 2 × Fin 2 := fun _ _ ↦ (1, 0)
  have hP : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hcap_pos : ∀ i, 0 < cap i := fun i ↦ by positivity
  have heps_pos : ∀ N, 0 < eps N := fun N ↦ by positivity
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    have hadd : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hadd
  have hpay : ∀ (j x : Fin 2) (ν : Fin 2 × Fin 2 → ℝ),
      payoffF P W cap 1 1 (j, x) ν = ((j : ℝ) + 1) * (if x = 0 then 2 else 1) := by
    intro j x ν
    have hexp : expectedCF P W x = if x = 0 then (2 : ℝ) else 1 := by
      rw [expectedCF_def, integral_const, probReal_univ, one_smul]
    have hcov : ∀ y : Fin 2, covariance (W x) (W y) P = 0 := by
      intro y
      dsimp only [W]
      exact covariance_const_left (if x = 0 then (2 : ℝ) else 1)
    simp [payoffF_apply, tildeF_apply, hexp, hcov, cap]
  have hNash : IsEpsNashSequence P W cap 1 1 2 eps a := by
    intro N hN
    refine ⟨?_, fun p b _ ↦ ?_⟩
    · rw [isFeasibleDensity_empiricalDist_iff]
      intro x
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hx : x = 0
      · subst hx
        simp only [a, cap, Fin.val_one, Nat.cast_one, ↓reduceIte, mul_one,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hN0]
        norm_num
      · simp [a, Ne.symm hx]
    · have hopt : payoffF P W cap 1 1 (a N p) (empiricalDist (a N)) = 4 := by
        change payoffF P W cap 1 1 (1, 0) (empiricalDist (a N)) = 4
        rw [hpay]
        norm_num
      have hbound : payoffF P W cap 1 1 b (replaceDist (a N) p b) ≤ 4 := by
        rcases b with ⟨j, x⟩
        rw [hpay]
        fin_cases j <;> fin_cases x <;> norm_num
      linarith [heps_pos N]
  refine ⟨Unit, mΩ, P, W, cap, 1, 1, 2, eps, a, hP, hcap_pos, heps_pos, heps_lim, hNash, ?_⟩
  exact exists_tendsto_isMFGSolution_of_isEpsNash (fun i ↦ (hcap_pos i).le) heps_lim hNash

end Witness

end Papers.arxiv_2607_03976
