module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.MainTheorems

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Corollary 1.3: Gate-Count Bounds and Twirled CNOT / Entangling Good Stabilizer Codes

This module formalizes Corollary 1.3 (`\label{cor:CNOTs-main}`, lines 159–167), Remark 2.1
(`\label{rmk:cyclic-local-twirl}`, lines 278–283), and Section 2.1 gate-count accounting (line 285
and Figure 2) of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer
Codes from Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`):

1. **Finite-$(k, d)$ Corollary 1.3 specializations with explicit $O(n \log n)$ gate counts**:
   `cnotTwirlCircuit_code_distance`, `cyclicCnotTwirlCircuit_code_distance`,
   `symmetrizedEntanglingCircuit_code_distance`, and
   `cyclicSymmetrizedEntanglingCircuit_code_distance` prove that depth $T = \lceil c \log n \rceil$
   locally twirled circuits realized by `TwirledCircuitSample` (`HasTwirledGateBounds`) use
   $(n / 2) T \le C_1 n \log n$ CNOT / two-qubit gates and $2 n T \le C_2 n \log n$ single-qubit
   Clifford gates and achieve
   $$p_{\mathrm{code}} \ge 1 - n^{-m} - 2^{k - n(1 - H_2(d / n) - \log_2(3)(d / n) - \delta)}.$$
2. **Asymptotic quantum Gilbert–Varshamov tradeoff corollaries**:
   `cnotTwirlCircuit_good_stabilizer_code`, `cyclicCnotTwirlCircuit_good_stabilizer_code`,
   `symmetrizedEntanglingCircuit_good_stabilizer_code`, and
   `cyclicSymmetrizedEntanglingCircuit_good_stabilizer_code` for $\rho \in (0, 3 / 4)$.
3. **Intended-domain non-vacuity witness**:
   `exists_good_stabilizer_code_parameters` instantiating Corollary 1.3 at positive rate $R > 0$
   and linear relative distance $\rho > 0$.

## Main declarations

* `Papers.arxiv_2608_18536.HasTwirledGateBounds`.
* `Papers.arxiv_2608_18536.cnotTwirlCircuit_code_distance`,
  `Papers.arxiv_2608_18536.cyclicCnotTwirlCircuit_code_distance`,
  `Papers.arxiv_2608_18536.symmetrizedEntanglingCircuit_code_distance`,
  `Papers.arxiv_2608_18536.cyclicSymmetrizedEntanglingCircuit_code_distance`.
* `Papers.arxiv_2608_18536.cnotTwirlCircuit_good_stabilizer_code`,
  `Papers.arxiv_2608_18536.cyclicCnotTwirlCircuit_good_stabilizer_code`,
  `Papers.arxiv_2608_18536.symmetrizedEntanglingCircuit_good_stabilizer_code`,
  `Papers.arxiv_2608_18536.cyclicSymmetrizedEntanglingCircuit_good_stabilizer_code`.
* `Papers.arxiv_2608_18536.exists_good_stabilizer_code_parameters`.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 1.2, Corollary 1.3 (`\label{cor:CNOTs-main}`, lines 159–167).
  - Section 2.1, Remark 2.1 (`\label{rmk:cyclic-local-twirl}`, lines 278–285) and Figure 2.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2608_18536

/-! ### 1. $O(n \log n)$ Gate-Count Realization Predicate and General Templates -/

/-- Explicit gate-count realization predicate for a locally twirled depth-$T$ random-matching
circuit distribution `randomMatchingCircuitDist hn p₂ T`: pushing
`twirledCircuitSamplePMF n q₁ g₀ T` forward along `TwirledCircuitSample.evalMatrix hn` equals
`randomMatchingCircuitDist hn p₂ T`, and every sampled circuit $C$ uses $(n / 2) T \le C_1 n \log n$
two-qubit core gates (e.g. CNOT gates) and $2 n T \le C_2 n \log n$ single-qubit Clifford twirl
gates while implementing an $n$-qubit Clifford unitary (`arxiv_ver.tex`, lines 160 & 285,
Figure 2). -/
def HasTwirledGateBounds {n : ℕ} (hn : Even n)
    (q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ))
    (g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (T : ℕ) (C₁ C₂ : ℝ) : Prop :=
  (twirledCircuitSamplePMF n q₁ g₀ T).map (TwirledCircuitSample.evalMatrix hn) =
    randomMatchingCircuitDist hn p₂ T ∧
  ∀ C ∈ (twirledCircuitSamplePMF n q₁ g₀ T).support,
    C.twoQubitGateCount = (n / 2) * T ∧
    C.singleQubitGateCount = 2 * n * T ∧
    (C.twoQubitGateCount : ℝ) ≤ C₁ * (n : ℝ) * Real.log n ∧
    (C.singleQubitGateCount : ℝ) ≤ C₂ * (n : ℝ) * Real.log n ∧
    IsClifford (C.evalMatrix hn)

/-- Definitional characterization of `HasTwirledGateBounds`. -/
@[simp] lemma hasTwirledGateBounds_iff {n : ℕ} (hn : Even n)
    (q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ))
    (g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ))
    (T : ℕ) (C₁ C₂ : ℝ) :
    HasTwirledGateBounds hn q₁ g₀ p₂ T C₁ C₂ ↔
      ((twirledCircuitSamplePMF n q₁ g₀ T).map (TwirledCircuitSample.evalMatrix hn) =
        randomMatchingCircuitDist hn p₂ T ∧
      ∀ C ∈ (twirledCircuitSamplePMF n q₁ g₀ T).support,
        C.twoQubitGateCount = (n / 2) * T ∧
        C.singleQubitGateCount = 2 * n * T ∧
        (C.twoQubitGateCount : ℝ) ≤ C₁ * (n : ℝ) * Real.log n ∧
        (C.singleQubitGateCount : ℝ) ≤ C₂ * (n : ℝ) * Real.log n ∧
        IsClifford (C.evalMatrix hn)) := Iff.rfl

/-- Logarithmic $O(n \log n)$ gate-count bounds for any depth-$\lceil c \log n \rceil$
`TwirledCircuitSample` when $n \ge 3$. -/
private lemma hasTwirledGateBounds_of_ceil {n : ℕ} (hn : Even n)
    {q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ)}
    {g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    {c : ℝ} (hc : 0 < c) (hn3 : 3 ≤ n)
    (hcliff : ∀ U ∈ (randomMatchingCircuitDist hn (twirledGateDist q₁ g₀)
      (Nat.ceil (c * Real.log n))).support, IsClifford U) :
    HasTwirledGateBounds hn q₁ g₀ (twirledGateDist q₁ g₀)
      (Nat.ceil (c * Real.log n)) (c + 1) (2 * c + 2) := by
  have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
    have hn_ge_e : Real.exp 1 ≤ (n : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := (le_of_lt Real.exp_one_lt_d9).trans (by norm_num)
      exact he3.trans (by exact_mod_cast hn3)
    have hlog := Real.log_le_log (Real.exp_pos 1) hn_ge_e
    rwa [Real.log_exp] at hlog
  have hceil_lt : (Nat.ceil (c * Real.log n) : ℝ) ≤ c * Real.log n + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hceil_le : (Nat.ceil (c * Real.log n) : ℝ) ≤ (c + 1) * Real.log n := by linarith
  have hn_div_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hmap := twirledCircuitSamplePMF_map_evalMatrix hn q₁ g₀ (Nat.ceil (c * Real.log n))
  refine ⟨hmap, fun C hC ↦ ?_⟩
  have hmemU : C.evalMatrix hn ∈
      (randomMatchingCircuitDist hn (twirledGateDist q₁ g₀)
        (Nat.ceil (c * Real.log n))).support := by
    rw [← hmap, PMF.mem_support_map_iff]; exact ⟨C, hC, rfl⟩
  refine ⟨C.twoQubitGateCount_eq, C.singleQubitGateCount_eq, ?_, ?_, hcliff _ hmemU⟩
  · rw [C.twoQubitGateCount_eq, Nat.cast_mul]
    have h1 : ((n / 2 : ℕ) : ℝ) * (Nat.ceil (c * Real.log n) : ℝ) ≤
        ((n : ℝ) / 2) * ((c + 1) * Real.log n) :=
      mul_le_mul hn_div_le hceil_le (by positivity) (by positivity)
    have h2 : ((n : ℝ) / 2) * ((c + 1) * Real.log n) ≤ (c + 1) * (n : ℝ) * Real.log n := by
      have hprod_nn : 0 ≤ (c + 1) * (n : ℝ) * Real.log n := by positivity
      linarith
    exact h1.trans h2
  · rw [C.singleQubitGateCount_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h1 : (2 * (n : ℝ)) * (Nat.ceil (c * Real.log n) : ℝ) ≤
        (2 * (n : ℝ)) * ((c + 1) * Real.log n) :=
      mul_le_mul_of_nonneg_left hceil_le (by positivity)
    linarith [show (2 * (n : ℝ)) * ((c + 1) * Real.log n) =
      (2 * c + 2) * (n : ℝ) * Real.log n by ring]

/-- General finite-$(k, d)$ Corollary 1.3 template for any locally twirled distribution
`twirledGateDist q₁ g₀` satisfying `UniversalityConditions`. -/
private theorem twirledGateCircuit_code_distance_aux
    {q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ)}
    {g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : UniversalityConditions (twirledGateDist q₁ g₀))
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ c > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      let T := Nat.ceil (c * Real.log n)
      HasTwirledGateBounds hn q₁ g₀ (twirledGateDist q₁ g₀) T C₁ C₂ ∧
      (∀ U ∈ (randomMatchingCircuitDist hn (twirledGateDist q₁ g₀) T).support, IsClifford U) ∧
      ∀ {k d : ℕ}, k ≤ n →
        1 - (n : ℝ) ^ (-m) -
            (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
              Real.logb 2 3 * ((d : ℝ) / n) - δ)) ≤
          (randomMatchingCircuitDist hn (twirledGateDist q₁ g₀) T).toMeasure.real
            {U | HasCodeDistanceAtLeast U k d} := by
  obtain ⟨c, hc, N₀, hmain⟩ := randomMatchingCircuit_good_stabilizer_code hp₂ hm hδ
  refine ⟨c, hc, c + 1, by positivity, 2 * c + 2, by positivity, max N₀ 4,
    fun {n} hn hnN ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 4) (le_trans (le_max_right _ _) hnN)
  obtain ⟨hcliff, hprob⟩ := hmain hn hn_N₀
  exact ⟨hasTwirledGateBounds_of_ceil hn hc hn3 hcliff, hcliff, hprob⟩

/-- General asymptotic Gilbert–Varshamov Corollary 1.3 template for any locally twirled
distribution `twirledGateDist q₁ g₀` satisfying `UniversalityConditions`. -/
private theorem twirledGateCircuit_good_stabilizer_code_aux
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' > 0,
      ∀ {q₁ : PMF (Matrix (Fin 2) (Fin 2) ℂ)}
        {g₀ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)},
        UniversalityConditions (twirledGateDist q₁ g₀) →
        ∀ {m : ℝ}, 0 < m →
          ∃ c > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
            let T := Nat.ceil (c * Real.log n)
            HasTwirledGateBounds hn q₁ g₀ (twirledGateDist q₁ g₀) T C₁ C₂ ∧
            (∀ U ∈ (randomMatchingCircuitDist hn (twirledGateDist q₁ g₀) T).support,
              IsClifford U) ∧
            ∀ {ρ R : ℝ}, 0 < ρ → ρ < 3 / 4 → 0 ≤ R →
              R ≤ 1 - Real.qaryEntropyBase 2 ρ - Real.logb 2 3 * ρ - ε →
                1 - (n : ℝ) ^ (-m) - (2 : ℝ) ^ (-c' * (n : ℝ)) ≤
                  (randomMatchingCircuitDist hn (twirledGateDist q₁ g₀) T).toMeasure.real
                    {U | HasCodeDistanceAtLeast U ⌊R * (n : ℝ)⌋₊ ⌊ρ * (n : ℝ)⌋₊} := by
  obtain ⟨c', hc', hunif⟩ := randomMatchingCircuit_asymptotic_good_code hε
  refine ⟨c', hc', fun {q₁ g₀} hp₂ {m} hm ↦ ?_⟩
  obtain ⟨c, hc, N₀, hmain⟩ := hunif hp₂ hm
  refine ⟨c, hc, c + 1, by positivity, 2 * c + 2, by positivity, max N₀ 4,
    fun {n} hn hnN ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hn3 : 3 ≤ n := le_trans (by decide : 3 ≤ 4) (le_trans (le_max_right _ _) hnN)
  obtain ⟨hcliff, hprob⟩ := hmain hn hn_N₀
  exact ⟨hasTwirledGateBounds_of_ceil hn hc hn3 hcliff, hcliff, hprob⟩

/-! ### 2. Finite-$(k, d)$ and Asymptotic Corollary 1.3 Theorems -/

/-- **Corollary 1.3 (Clifford-twirled CNOT code-distance bound & $O(n \log n)$ gate counts,
lines 159–163 & 285)**:
for any $m, \delta > 0$, depth $T = \lceil c \log n \rceil$ Clifford-twirled CNOT random-matching
circuits use $(n / 2) T \le C_1 n \log n$ CNOT gates and $2 n T \le C_2 n \log n$ single-qubit
Clifford gates (`HasTwirledGateBounds`) and define an $[n, k]$ stabilizer code of distance at least
$d + 1$ with probability at least
$1 - n^{-m} - 2^{k - n(1 - H_2(d / n) - \log_2(3)(d / n) - \delta)}$. -/
theorem cnotTwirlCircuit_code_distance {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ c > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      let T := Nat.ceil (c * Real.log n)
      HasTwirledGateBounds hn uniformSingleCliffordPMF (PMF.pure cnotMat) cnotTwirlDist T C₁ C₂ ∧
      (∀ U ∈ (randomMatchingCircuitDist hn cnotTwirlDist T).support, IsClifford U) ∧
      ∀ {k d : ℕ}, k ≤ n →
        1 - (n : ℝ) ^ (-m) -
            (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
              Real.logb 2 3 * ((d : ℝ) / n) - δ)) ≤
          (randomMatchingCircuitDist hn cnotTwirlDist T).toMeasure.real
            {U | HasCodeDistanceAtLeast U k d} :=
  twirledGateCircuit_code_distance_aux universalityConditions_cnotTwirlDist hm hδ

/-- **Corollary 1.3 & Remark 2.1 (Cyclic-twirled CNOT code-distance bound & $O(n \log n)$ gate
counts, `\label{cor:CNOTs-main}` & `\label{rmk:cyclic-local-twirl}`, lines 159–165 & 278–285)**:
replacing uniform single-qubit Clifford twirls by the $3$-element cyclic set $\{I, R, R^2\}$
(`cyclicLocalTwirlPMF`) preserves Corollary 1.3's finite-$(k, d)$ probability bound and
$O(n \log n)$ CNOT and single-qubit Clifford gate counts. -/
theorem cyclicCnotTwirlCircuit_code_distance {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ c > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      let T := Nat.ceil (c * Real.log n)
      HasTwirledGateBounds hn cyclicLocalTwirlPMF (PMF.pure cnotMat) cyclicCnotTwirlDist T C₁ C₂ ∧
      (∀ U ∈ (randomMatchingCircuitDist hn cyclicCnotTwirlDist T).support, IsClifford U) ∧
      ∀ {k d : ℕ}, k ≤ n →
        1 - (n : ℝ) ^ (-m) -
            (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
              Real.logb 2 3 * ((d : ℝ) / n) - δ)) ≤
          (randomMatchingCircuitDist hn cyclicCnotTwirlDist T).toMeasure.real
            {U | HasCodeDistanceAtLeast U k d} :=
  twirledGateCircuit_code_distance_aux universalityConditions_cyclicCnotTwirlDist hm hδ

/-- **Corollary 1.3 (Symmetrized entangling Clifford code-distance bound & $O(n \log n)$ gate
counts, lines 164–167)**:
finite-$(k, d)$ code-distance bound and $O(n \log n)$ gate counts for any entangling two-qubit
Clifford gate $G_0 \in \mathcal{C}_2$ mixed symmetrically with $G_0^\dagger$ under uniform
single-qubit Clifford twirls. -/
theorem symmetrizedEntanglingCircuit_code_distance
    {G₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG₀c : IsClifford G₀) (hG₀e : IsEntanglingGate2 G₀)
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ c > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      let T := Nat.ceil (c * Real.log n)
      let g₀ := (PMF.uniformFintype Bool).map fun b : Bool ↦ if b then G₀ᴴ else G₀
      HasTwirledGateBounds hn uniformSingleCliffordPMF g₀
        (symmetrizedEntanglingTwirlDist uniformSingleCliffordPMF G₀) T C₁ C₂ ∧
      (∀ U ∈ (randomMatchingCircuitDist hn
          (symmetrizedEntanglingTwirlDist uniformSingleCliffordPMF G₀) T).support,
        IsClifford U) ∧
      ∀ {k d : ℕ}, k ≤ n →
        1 - (n : ℝ) ^ (-m) -
            (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
              Real.logb 2 3 * ((d : ℝ) / n) - δ)) ≤
          (randomMatchingCircuitDist hn
              (symmetrizedEntanglingTwirlDist uniformSingleCliffordPMF G₀) T).toMeasure.real
            {U | HasCodeDistanceAtLeast U k d} :=
  twirledGateCircuit_code_distance_aux
    (universalityConditions_uniformSymmetrizedEntanglingTwirlDist hG₀c hG₀e) hm hδ

/-- **Corollary 1.3 & Remark 2.1 (Cyclic-twirled symmetrized entangling Clifford code-distance
bound & $O(n \log n)$ gate counts, lines 164–167 & 278–283)**:
finite-$(k, d)$ code-distance bound and $O(n \log n)$ gate counts for any entangling two-qubit
Clifford gate $G_0 \in \mathcal{C}_2$ mixed symmetrically with $G_0^\dagger$ under cyclic
$\{I, R, R^2\}$ twirls. -/
theorem cyclicSymmetrizedEntanglingCircuit_code_distance
    {G₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG₀c : IsClifford G₀) (hG₀e : IsEntanglingGate2 G₀)
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ c > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      let T := Nat.ceil (c * Real.log n)
      let g₀ := (PMF.uniformFintype Bool).map fun b : Bool ↦ if b then G₀ᴴ else G₀
      HasTwirledGateBounds hn cyclicLocalTwirlPMF g₀
        (symmetrizedEntanglingTwirlDist cyclicLocalTwirlPMF G₀) T C₁ C₂ ∧
      (∀ U ∈ (randomMatchingCircuitDist hn
          (symmetrizedEntanglingTwirlDist cyclicLocalTwirlPMF G₀) T).support,
        IsClifford U) ∧
      ∀ {k d : ℕ}, k ≤ n →
        1 - (n : ℝ) ^ (-m) -
            (2 : ℝ) ^ ((k : ℝ) - (n : ℝ) * (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) -
              Real.logb 2 3 * ((d : ℝ) / n) - δ)) ≤
          (randomMatchingCircuitDist hn
              (symmetrizedEntanglingTwirlDist cyclicLocalTwirlPMF G₀) T).toMeasure.real
            {U | HasCodeDistanceAtLeast U k d} :=
  twirledGateCircuit_code_distance_aux
    (universalityConditions_cyclicSymmetrizedEntanglingTwirlDist hG₀c hG₀e) hm hδ

/-- **Corollary 1.3 (Clifford-twirled CNOT good stabilizer codes,
lines 159–166 & 285)**:
for every fixed $\varepsilon > 0$, there exists $c' > 0$ (depending only on $\varepsilon$) such
that for every $m > 0$, depth $T = \lceil c \log n \rceil$ random-matching circuits using
Clifford-twirled CNOT gates `cnotTwirlDist` use $(n / 2) T \le C_1 n \log n$ CNOT gates and
$2 n T \le C_2 n \log n$ single-qubit Clifford gates and, uniformly for all $\rho \in (0, 3 / 4)$
and $R \ge 0$ below the quantum Gilbert–Varshamov tradeoff, succeed with probability at least
$1 - n^{-m} - 2^{-c' n}$. -/
theorem cnotTwirlCircuit_good_stabilizer_code {ε : ℝ} (hε : 0 < ε) :
    ∃ c' > 0, ∀ {m : ℝ}, 0 < m →
      ∃ c > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
        let T := Nat.ceil (c * Real.log n)
        HasTwirledGateBounds hn uniformSingleCliffordPMF (PMF.pure cnotMat)
          cnotTwirlDist T C₁ C₂ ∧
        (∀ U ∈ (randomMatchingCircuitDist hn cnotTwirlDist T).support, IsClifford U) ∧
        ∀ {ρ R : ℝ}, 0 < ρ → ρ < 3 / 4 → 0 ≤ R →
          R ≤ 1 - Real.qaryEntropyBase 2 ρ - Real.logb 2 3 * ρ - ε →
            1 - (n : ℝ) ^ (-m) - (2 : ℝ) ^ (-c' * (n : ℝ)) ≤
              (randomMatchingCircuitDist hn cnotTwirlDist T).toMeasure.real
                {U | HasCodeDistanceAtLeast U ⌊R * (n : ℝ)⌋₊ ⌊ρ * (n : ℝ)⌋₊} := by
  obtain ⟨c', hc', haux⟩ := twirledGateCircuit_good_stabilizer_code_aux hε
  exact ⟨c', hc', fun {m} hm ↦ haux universalityConditions_cnotTwirlDist hm⟩

/-- **Corollary 1.3 & Remark 2.1 (Cyclic-twirled CNOT good stabilizer codes,
`\label{cor:CNOTs-main}` & `\label{rmk:cyclic-local-twirl}`, lines 159–166 & 278–285)**:
depth $T = \lceil c \log n \rceil$ random-matching circuits using CNOT gates twirled only by the
$3$-element cyclic local Clifford set $\{I, R, R^2\}$ (`cyclicCnotTwirlDist`) use
$(n / 2) T \le C_1 n \log n$ CNOT gates and $2 n T \le C_2 n \log n$ cyclic single-qubit Clifford
gates and achieve the uniform quantum Gilbert–Varshamov rate–distance tradeoff. -/
theorem cyclicCnotTwirlCircuit_good_stabilizer_code {ε : ℝ} (hε : 0 < ε) :
    ∃ c' > 0, ∀ {m : ℝ}, 0 < m →
      ∃ c > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
        let T := Nat.ceil (c * Real.log n)
        HasTwirledGateBounds hn cyclicLocalTwirlPMF (PMF.pure cnotMat)
          cyclicCnotTwirlDist T C₁ C₂ ∧
        (∀ U ∈ (randomMatchingCircuitDist hn cyclicCnotTwirlDist T).support, IsClifford U) ∧
        ∀ {ρ R : ℝ}, 0 < ρ → ρ < 3 / 4 → 0 ≤ R →
          R ≤ 1 - Real.qaryEntropyBase 2 ρ - Real.logb 2 3 * ρ - ε →
            1 - (n : ℝ) ^ (-m) - (2 : ℝ) ^ (-c' * (n : ℝ)) ≤
              (randomMatchingCircuitDist hn cyclicCnotTwirlDist T).toMeasure.real
                {U | HasCodeDistanceAtLeast U ⌊R * (n : ℝ)⌋₊ ⌊ρ * (n : ℝ)⌋₊} := by
  obtain ⟨c', hc', haux⟩ := twirledGateCircuit_good_stabilizer_code_aux hε
  exact ⟨c', hc', fun {m} hm ↦ haux universalityConditions_cyclicCnotTwirlDist hm⟩

/-- **Corollary 1.3 (Arbitrary entangling Clifford gate good stabilizer codes, lines 164–167)**:
for every fixed $\varepsilon > 0$, there exists $c' > 0$ (depending only on $\varepsilon$) such
that for any entangling two-qubit Clifford gate $G_0 \in \mathcal{C}_2$ and any $m > 0$, depth
$T = \lceil c \log n \rceil$ random-matching circuits choosing equiprobably between $G_0$ and
$G_0^\dagger$ with uniform single-qubit Clifford twirls use $(n / 2) T \le C_1 n \log n$ two-qubit
gates and $2 n T \le C_2 n \log n$ single-qubit Clifford gates and achieve the uniform quantum
Gilbert–Varshamov rate–distance tradeoff. -/
theorem symmetrizedEntanglingCircuit_good_stabilizer_code {ε : ℝ} (hε : 0 < ε) :
    ∃ c' > 0,
      ∀ {G₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ},
        IsClifford G₀ → IsEntanglingGate2 G₀ →
        ∀ {m : ℝ}, 0 < m →
          ∃ c > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
            let T := Nat.ceil (c * Real.log n)
            let g₀ := (PMF.uniformFintype Bool).map fun b : Bool ↦ if b then G₀ᴴ else G₀
            HasTwirledGateBounds hn uniformSingleCliffordPMF g₀
              (symmetrizedEntanglingTwirlDist uniformSingleCliffordPMF G₀) T C₁ C₂ ∧
            (∀ U ∈ (randomMatchingCircuitDist hn
                (symmetrizedEntanglingTwirlDist uniformSingleCliffordPMF G₀) T).support,
              IsClifford U) ∧
            ∀ {ρ R : ℝ}, 0 < ρ → ρ < 3 / 4 → 0 ≤ R →
              R ≤ 1 - Real.qaryEntropyBase 2 ρ - Real.logb 2 3 * ρ - ε →
                1 - (n : ℝ) ^ (-m) - (2 : ℝ) ^ (-c' * (n : ℝ)) ≤
                  (randomMatchingCircuitDist hn
                      (symmetrizedEntanglingTwirlDist uniformSingleCliffordPMF G₀)
                      T).toMeasure.real
                    {U | HasCodeDistanceAtLeast U ⌊R * (n : ℝ)⌋₊ ⌊ρ * (n : ℝ)⌋₊} := by
  obtain ⟨c', hc', haux⟩ := twirledGateCircuit_good_stabilizer_code_aux hε
  exact ⟨c', hc', fun {G₀} hG₀c hG₀e {m} hm ↦
    haux (universalityConditions_uniformSymmetrizedEntanglingTwirlDist hG₀c hG₀e) hm⟩

/-- **Corollary 1.3 & Remark 2.1 (Cyclic-twirled entangling Clifford gate good stabilizer codes,
lines 164–167 & 278–283)**:
for every fixed $\varepsilon > 0$, there exists $c' > 0$ (depending only on $\varepsilon$) such
that for any entangling two-qubit Clifford gate $G_0 \in \mathcal{C}_2$ and any $m > 0$, depth
$T = \lceil c \log n \rceil$ random-matching circuits choosing equiprobably between $G_0$ and
$G_0^\dagger$ with cyclic $\{I, R, R^2\}$ single-qubit twirls use $(n / 2) T \le C_1 n \log n$
two-qubit gates and $2 n T \le C_2 n \log n$ single-qubit Clifford gates and achieve the uniform
quantum Gilbert–Varshamov rate–distance tradeoff. -/
theorem cyclicSymmetrizedEntanglingCircuit_good_stabilizer_code {ε : ℝ} (hε : 0 < ε) :
    ∃ c' > 0,
      ∀ {G₀ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ},
        IsClifford G₀ → IsEntanglingGate2 G₀ →
        ∀ {m : ℝ}, 0 < m →
          ∃ c > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
            let T := Nat.ceil (c * Real.log n)
            let g₀ := (PMF.uniformFintype Bool).map fun b : Bool ↦ if b then G₀ᴴ else G₀
            HasTwirledGateBounds hn cyclicLocalTwirlPMF g₀
              (symmetrizedEntanglingTwirlDist cyclicLocalTwirlPMF G₀) T C₁ C₂ ∧
            (∀ U ∈ (randomMatchingCircuitDist hn
                (symmetrizedEntanglingTwirlDist cyclicLocalTwirlPMF G₀) T).support,
              IsClifford U) ∧
            ∀ {ρ R : ℝ}, 0 < ρ → ρ < 3 / 4 → 0 ≤ R →
              R ≤ 1 - Real.qaryEntropyBase 2 ρ - Real.logb 2 3 * ρ - ε →
                1 - (n : ℝ) ^ (-m) - (2 : ℝ) ^ (-c' * (n : ℝ)) ≤
                  (randomMatchingCircuitDist hn
                      (symmetrizedEntanglingTwirlDist cyclicLocalTwirlPMF G₀)
                      T).toMeasure.real
                    {U | HasCodeDistanceAtLeast U ⌊R * (n : ℝ)⌋₊ ⌊ρ * (n : ℝ)⌋₊} := by
  obtain ⟨c', hc', haux⟩ := twirledGateCircuit_good_stabilizer_code_aux hε
  exact ⟨c', hc', fun {G₀} hG₀c hG₀e {m} hm ↦
    haux (universalityConditions_cyclicSymmetrizedEntanglingTwirlDist hG₀c hG₀e) hm⟩

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

/-- **Intended-domain non-vacuity witness**:
there exist strictly positive rate $R > 0$, strictly positive relative distance $\rho > 0$, depth
constant $c > 0$, and threshold $N$ such that for every even $n \ge N$,
$1 \le \lfloor R n \rfloor$, $1 \le \lfloor \rho n \rfloor$, and a depth-$\lceil c \log n \rceil$
Clifford-twirled CNOT random-matching circuit produces a genuine $n$-qubit Clifford unitary $U$
encoding an $[n, \lfloor R n \rfloor, \ge \lfloor \rho n \rfloor + 1]$ good quantum stabilizer code
with probability $> 1 / 2$. -/
theorem exists_good_stabilizer_code_parameters :
    ∃ R > 0, ∃ ρ > 0, ∃ c > 0, ∃ N : ℕ, ∀ {n : ℕ} (hn : Even n), N ≤ n →
      1 ≤ ⌊R * (n : ℝ)⌋₊ ∧ 1 ≤ ⌊ρ * (n : ℝ)⌋₊ ∧
      (1 / 2 : ℝ) <
        (randomMatchingCircuitDist hn cnotTwirlDist
            (Nat.ceil (c * Real.log n))).toMeasure.real
          {U | HasCodeDistanceAtLeast U ⌊R * (n : ℝ)⌋₊ ⌊ρ * (n : ℝ)⌋₊} ∧
      ∃ U ∈ (randomMatchingCircuitDist hn cnotTwirlDist (Nat.ceil (c * Real.log n))).support,
        IsClifford U ∧ HasCodeDistanceAtLeast U ⌊R * (n : ℝ)⌋₊ ⌊ρ * (n : ℝ)⌋₊ := by
  let f : ℝ → ℝ := fun x ↦ Real.qaryEntropyBase 2 x + Real.logb 2 3 * x
  have hf_cont : Continuous f :=
    (Real.qaryEntropyBase_continuous 2).add (continuous_const.mul continuous_id)
  have hf_zero : f 0 = 0 := by
    simp [f, Real.qaryEntropyBase_zero]
  have hnhds := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) (1 / 2) (by norm_num)
  rcases hnhds with ⟨η, hη, hball⟩
  let ρ : ℝ := min (η / 2) (1 / 4)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : ρ < 3 / 4 := by
    have : ρ ≤ 1 / 4 := min_le_right _ _
    linarith
  have hf_ρ : f ρ < 1 / 2 := by
    have hdist : dist ρ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]
      have : ρ ≤ η / 2 := min_le_left _ _
      linarith
    have hb := hball hdist
    rw [hf_zero, Real.dist_eq, sub_zero] at hb
    exact (le_abs_self _).trans_lt hb
  obtain ⟨c', hc', hunif⟩ := cnotTwirlCircuit_good_stabilizer_code (ε := 1 / 4) (by norm_num)
  obtain ⟨c, hc, _, _, _, _, N₀, hcode⟩ := hunif (m := 1) (by norm_num)
  let N₁ : ℕ := max N₀ (max 5 (max (Nat.ceil (1 / ρ)) (Nat.ceil (3 / c'))))
  refine ⟨1 / 4, by norm_num, ρ, hρ_pos, c, hc, N₁, fun {n} hn hnN ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hn_ge5 : 5 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnN)
  have hn_ρ : Nat.ceil (1 / ρ) ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnN))
  have hn_c' : Nat.ceil (3 / c') ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnN))
  have hk_ge1 : 1 ≤ ⌊(1 / 4 : ℝ) * (n : ℝ)⌋₊ := by
    refine Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ?_)
    refine Nat.floor_pos.mpr ?_
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge5
    linarith
  have hd_ge1 : 1 ≤ ⌊ρ * (n : ℝ)⌋₊ := by
    refine Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ?_)
    refine Nat.floor_pos.mpr ?_
    have hceil : 1 / ρ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_ρ)
    have hm1 := mul_le_mul_of_nonneg_left hceil hρ_pos.le
    rwa [mul_one_div_cancel hρ_pos.ne'] at hm1
  obtain ⟨_, hcliff, hprob_all⟩ := hcode hn hn_N₀
  have hprob := hprob_all (ρ := ρ) (R := 1 / 4) hρ_pos hρ_lt (by norm_num)
    (by dsimp [f] at hf_ρ; linarith)
  have hnr_pos : (0 : ℝ) < n := by positivity
  have hnm_le : (n : ℝ) ^ (-1 : ℝ) ≤ 1 / 5 := by
    rw [Real.rpow_neg hnr_pos.le, Real.rpow_one, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hn_ge5)
  have h2_le : (2 : ℝ) ^ (-c' * (n : ℝ)) ≤ 1 / 8 := by
    have hc'n : 3 ≤ c' * (n : ℝ) := by
      have hceil : 3 / c' ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_c')
      have hm1 := mul_le_mul_of_nonneg_left hceil hc'.le
      rwa [mul_div_cancel₀ _ hc'.ne'] at hm1
    have hpow3 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by norm_num
    rw [← hpow3]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hprob_gt :
      (1 / 2 : ℝ) <
        (randomMatchingCircuitDist hn cnotTwirlDist
            (Nat.ceil (c * Real.log n))).toMeasure.real
          {U | HasCodeDistanceAtLeast U ⌊(1 / 4 : ℝ) * (n : ℝ)⌋₊ ⌊ρ * (n : ℝ)⌋₊} := by
    linarith
  refine ⟨hk_ge1, hd_ge1, hprob_gt, ?_⟩
  by_contra hnone
  push Not at hnone
  let μ_dist := randomMatchingCircuitDist hn cnotTwirlDist (Nat.ceil (c * Real.log n))
  let Good := {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ |
    HasCodeDistanceAtLeast U ⌊(1 / 4 : ℝ) * (n : ℝ)⌋₊ ⌊ρ * (n : ℝ)⌋₊}
  have hzero : μ_dist.toMeasure Good = 0 := by
    rw [PMF.toMeasure_apply μ_dist measurableSet_hasCodeDistanceAtLeast]
    refine tsum_eq_zero_iff.mpr fun U ↦ ?_
    by_cases hU : U ∈ μ_dist.support
    · have hnotG : U ∉ Good := hnone U hU (hcliff U hU)
      exact Set.indicator_of_notMem hnotG _
    · have h0 : μ_dist U = 0 := by simpa [PMF.mem_support_iff] using hU
      simp [h0]
  have hreal_zero : μ_dist.toMeasure.real Good = 0 := by
    simp [Measure.real_def, hzero]
  linarith

end Papers.arxiv_2608_18536
