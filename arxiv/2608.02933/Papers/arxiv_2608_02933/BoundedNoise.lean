module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2608_02933.Anisotropic
public import Papers.arxiv_2608_02933.AnisotropicSampling
public import Papers.arxiv_2608_02933.Defs
public import Papers.arxiv_2608_02933.Sampling
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Process.HittingTime
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Bounded-Noise Escape Thresholds, Probabilistic Escape, and Unbounded Noise

Bounded random perturbations, worst-case escape thresholds, positive-probability and almost-sure
escape for independent and Markov noise, and unbounded-support degeneration for `arXiv:2608.02933`
(*From Flows to Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape*), formalized
under standard Lean axioms:

1. **Bounded-noise orbits and worst-case threshold**: perturbed dynamics $X_{k+1} = F(X_k)+\xi_k$,
   continuity in initial state and finite kick word, pathwise compact safety (deterministic and
   a.s. under support containment) for $h r < \mu_{h, C}(A)$, and finite escaping words for
   $h r > \mu_{h, C}(A)$.
2. **Worst-case escape threshold and sampling limit**: $r_{\mathrm{esc}, C}(h) = \mu_{h, C}(A)/h$,
   safe-rate supremum identity, and Euclidean and anisotropic convergence to $\mu(A)$ and $\mu_C(A)$
   at rate $O(h)$.
3. **Probabilistic escape and Markov exit bounds**: discrete first-exit time stopping property,
   positive-probability escape from an interior escaping word under independent full-support noise,
   geometric tail decay, a.s. exit, and expected exit time $\le N / p$ under uniform $N$-step
   minorization, plus an additive-noise Markov kernel and scalar witness.
4. **Unbounded-noise degeneration**: open-positive measures on nontrivial real normed spaces give
   positive measure to $\{z : \|z\| > R\}$, so their support is unbounded.

## Main declarations

* `boundedNoiseOrbit`, `exists_compact_safety_of_lt_discreteAnisotropicIntensity`,
  `exists_compact_basin_safety_of_lt_sampledAnisotropicIntensity`,
  `ae_forall_boundedNoiseOrbit_mem_of_support_subset`,
  `exists_escaping_word_of_gt_sampledAnisotropicIntensity`,
  `anisotropicEscapeThreshold`, `escapeThreshold`,
  `anisotropicEscapeThreshold_eq_sSup_safeRates`, `escapeThreshold_bounds`,
  `anisotropicEscapeThreshold_bounds`, `discreteExitTime`, `pos_prob_exit_of_robust_escaping_word`,
  `markovChainKernel_exit_tail_le_pow`, `markovChainKernel_exit_ae_lt_top`,
  `markovChainKernel_lintegral_exit_le`, `additiveNoiseKernel`,
  `scalar_contraction_uniform_exit_witness`, `measure_norm_gt_pos_of_isOpenPosMeasure`,
  `not_isBounded_support_of_isOpenPosMeasure`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933`):
  `\label{eq:bounded-random-recurrence}`, `\label{thm:bounded-noise-threshold}`,
  `\label{eq:finite-exit-characterization}`, `\label{def:escape-threshold}`,
  `\label{cor:bounded-noise}`, `\label{prop:probabilistic-escape}`,
  `\label{eq:uniform-exit-minorization}`, `\label{subsec:nonautonomous-and-unbounded}`.
-/

public section
noncomputable section

open Asymptotics Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Bounded Random Recurrence and Worst-Case Threshold -/

section BoundedNoiseThreshold
section OrbitDefs
variable {E : Type*} [Add E]

/-- Recursively defined perturbed discrete orbit $X_{k+1} = F(X_k) + \xi_k$ starting from `x₀`.
-/
def boundedNoiseOrbit (F : E → E) (x₀ : E) (ξ : ℕ → E) : ℕ → E
  | 0 => x₀
  | k + 1 => F (boundedNoiseOrbit F x₀ ξ k) + ξ k

theorem boundedNoiseOrbit_def (F : E → E) (x₀ : E) (ξ : ℕ → E) :
    boundedNoiseOrbit F x₀ ξ = fun n ↦ Nat.rec x₀ (fun k xk ↦ F xk + ξ k) n := by
  ext n; induction n with
  | zero => simp [boundedNoiseOrbit]
  | succ k ih => simp [boundedNoiseOrbit, ih]

@[simp, grind =] theorem boundedNoiseOrbit_zero (F : E → E) (x₀ : E) (ξ : ℕ → E) :
    boundedNoiseOrbit F x₀ ξ 0 = x₀ := by simp [boundedNoiseOrbit]

@[simp, grind =] theorem boundedNoiseOrbit_succ (F : E → E) (x₀ : E) (ξ : ℕ → E) (k : ℕ) :
    boundedNoiseOrbit F x₀ ξ (k + 1) = F (boundedNoiseOrbit F x₀ ξ k) + ξ k := by
  simp [boundedNoiseOrbit]

end OrbitDefs

section ContinuousOrbit
variable {E : Type*} [NormedAddCommGroup E]

/-- Finite-step dependence of `boundedNoiseOrbit F x₀` on `x₀` and the first `N` kicks is
continuous whenever `F` is continuous. -/
theorem continuous_boundedNoiseOrbit_fin {F : E → E} (hF : Continuous F) (N : ℕ) :
    Continuous (fun p : E × (Fin N → E) ↦
      boundedNoiseOrbit F p.1 (fun k ↦ if h : k < N then p.2 ⟨k, h⟩ else 0) N) := by
  suffices h : ∀ n ≤ N, Continuous (fun p : E × (Fin N → E) ↦
      boundedNoiseOrbit F p.1 (fun k ↦ if h : k < N then p.2 ⟨k, h⟩ else 0) n) from h N le_rfl
  intro n hn; induction n with
  | zero => simpa only [boundedNoiseOrbit_zero] using continuous_fst
  | succ n ih =>
    have hn_lt : n < N := hn
    refine ((hF.comp (ih (Nat.le_of_succ_le hn))).add
      ((continuous_apply (⟨n, hn_lt⟩ : Fin N)).comp continuous_snd)).congr fun p ↦ ?_
    simp [boundedNoiseOrbit_succ, hn_lt]

end ContinuousOrbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bridging `boundedNoiseOrbit` into `discreteAnisotropicExactReachable`: if `x₀ ∈ A` and every
kick before time `N` lies in `r₀ • C` (`0 ≤ r₀ < ρ`), the state at time `N` lies in
`discreteAnisotropicExactReachable F C ρ A N`. -/
theorem boundedNoiseOrbit_mem_discreteAnisotropicExactReachable {F : E → E} {C A : Set E}
    (hC : IsDisturbanceBody C) {r₀ ρ : ℝ} (hr₀ : 0 ≤ r₀) (hρ : r₀ < ρ) {x₀ : E} (hx₀ : x₀ ∈ A)
    {ξ : ℕ → E} {N : ℕ} (hξ : ∀ k < N, ξ k ∈ r₀ • C) :
    boundedNoiseOrbit F x₀ ξ N ∈ discreteAnisotropicExactReachable F C ρ A N := by
  have hρ_pos : 0 < ρ := hr₀.trans_lt hρ
  induction N with
  | zero => simpa using hx₀
  | succ k ih =>
    rw [discreteAnisotropicExactReachable_succ_of_pos F C hρ_pos]
    refine ⟨boundedNoiseOrbit F x₀ ξ k, ih fun j hj ↦ hξ j (Nat.lt_succ_of_lt hj), ?_⟩
    rw [boundedNoiseOrbit_succ, add_sub_cancel_left]
    rcases hr₀.eq_or_lt with rfl | hr₀_pos
    · obtain ⟨c, _, hc⟩ := hξ k (Nat.lt_succ_self k)
      dsimp only at hc; rw [zero_smul] at hc; simpa [← hc] using hρ_pos
    · exact ((hC.gauge_le_iff hr₀_pos).mpr (hξ k (Nat.lt_succ_self k))).trans_lt hρ

/-- **General worst-case bounded-noise safety**: if `0 ≤ r₀ < discreteAnisotropicIntensity F C A`,
there is a compact `K ⋐ discreteBasin F A` containing every `boundedNoiseOrbit F x₀ ξ n` for
`x₀ ∈ A` and `ξ k ∈ r₀ • C`. -/
theorem exists_compact_safety_of_lt_discreteAnisotropicIntensity {F : E → E} {C A : Set E}
    (hC : IsDisturbanceBody C) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hlt : r₀ < discreteAnisotropicIntensity F C A) :
    ∃ K : Set E, CompactlyContained K (discreteBasin F A) ∧
      ∀ x₀ ∈ A, ∀ ξ : ℕ → E, (∀ k : ℕ, ξ k ∈ r₀ • C) →
        ∀ n : ℕ, boundedNoiseOrbit F x₀ ξ n ∈ K := by
  let ρ : ℝ := (r₀ + discreteAnisotropicIntensity F C A) / 2
  have hρ_gt : r₀ < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < discreteAnisotropicIntensity F C A := by dsimp [ρ]; linarith
  obtain ⟨K, hK, hsubK⟩ := admissible_of_lt_discreteAnisotropicIntensity (hr₀.trans hρ_gt.le) hρ_lt
  exact ⟨K, hK, fun x₀ hx₀ ξ hξ n ↦ hsubK (subset_closure
    (mem_discreteAnisotropicReachableSet_iff.mpr
      ⟨n, boundedNoiseOrbit_mem_discreteAnisotropicExactReachable hC hr₀ hρ_gt hx₀
        fun k _ ↦ hξ k⟩))⟩

/-- **Worst-case bounded-noise threshold, safety half** for sampled flows $F_h = \phi^h$: when
`0 ≤ r` and `h * r < sampledAnisotropicIntensity f h C A`, there exists `K ⋐ basin f A`
independent of `ξ` containing all orbits starting in `A` with kicks in `(h * r) • C`. -/
theorem exists_compact_basin_safety_of_lt_sampledAnisotropicIntensity [ProperSpace E]
    {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {C A : Set E}
    (hC : IsDisturbanceBody C) (hA : IsAttractor f A) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r)
    (hlt : h * r < sampledAnisotropicIntensity f h C A) :
    ∃ K : Set E, CompactlyContained K (basin f A) ∧
      ∀ x₀ ∈ A, ∀ ξ : ℕ → E, (∀ k : ℕ, ξ k ∈ (h * r) • C) →
        ∀ n : ℕ, boundedNoiseOrbit (forwardFlow f h) x₀ ξ n ∈ K := by
  obtain ⟨K, hK, hsafe⟩ := exists_compact_safety_of_lt_discreteAnisotropicIntensity hC
    (mul_nonneg hh.le hr) hlt
  exact ⟨K, discreteBasin_forwardFlow_eq_basin hlip hf hA hh ▸ hK, hsafe⟩

/-- **Almost-sure sample-path safety** from random-variable support containment
$\mathrm{supp}(\xi_k) \subseteq h r C$ (`h * r < sampledAnisotropicIntensity f h C A`). -/
theorem ae_forall_boundedNoiseOrbit_mem_of_support_subset [ProperSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {f : E → E} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {C A : Set E} (hC : IsDisturbanceBody C) (hA : IsAttractor f A)
    {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hlt : h * r < sampledAnisotropicIntensity f h C A)
    {ξ : ℕ → Ω → E} (hξm : ∀ k : ℕ, AEMeasurable (ξ k) P)
    (hsupp : ∀ k : ℕ, (P.map (ξ k)).support ⊆ (h * r) • C) :
    ∃ K : Set E, CompactlyContained K (basin f A) ∧
      ∀ᵐ ω ∂P, ∀ x₀ ∈ A, ∀ n : ℕ,
        boundedNoiseOrbit (forwardFlow f h) x₀ (fun k ↦ ξ k ω) n ∈ K := by
  obtain ⟨K, hK, hsafe⟩ := exists_compact_basin_safety_of_lt_sampledAnisotropicIntensity
    hlip hf hC hA hh hr hlt
  have hcl : IsClosed ((h * r) • C) := by
    rcases hr.eq_or_lt with rfl | _
    · have : (h * (0 : ℝ)) • C = ({0} : Set E) := by
        rw [mul_zero, zero_smul_set hC.nonempty]; ext z; exact Set.mem_zero
      exact this ▸ isClosed_singleton
    · exact (hC.isCompact.image (continuous_id.const_smul (h * r))).isClosed
  have hae_k : ∀ k : ℕ, ∀ᵐ ω ∂P, ξ k ω ∈ (h * r) • C := fun k ↦ by
    have hcompl : (P.map (ξ k)) (((h * r) • C)ᶜ) = 0 :=
      measure_mono_null (compl_subset_compl.mpr (hsupp k)) Measure.measure_compl_support
    rw [Measure.map_apply_of_aemeasurable (hξm k) hcl.measurableSet.compl] at hcompl
    exact ae_iff.mpr hcompl
  exact ⟨K, hK, (ae_all_iff.mpr hae_k).mono fun ω hω x₀ hx₀ n ↦
    hsafe x₀ hx₀ (fun k ↦ ξ k ω) hω n⟩

/-- **Worst-case bounded-noise threshold, escape half**: assuming finite-exit characterization,
finite intensity `sampledAnisotropicIntensityENNReal f h C A ≠ ⊤`, and
`sampledAnisotropicIntensity f h C A < h * r`, there exists a finite admissible kick word
`∀ k < N, e k ∈ (h * r) • C` (`gauge C (e k) < h * r`) escaping `basin f A` at time `N ≥ 1`. -/
theorem exists_escaping_word_of_gt_sampledAnisotropicIntensity [ProperSpace E]
    {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {C A : Set E}
    (hC : IsDisturbanceBody C) (hA : IsAttractor f A) {h r : ℝ} (hh : 0 < h)
    (hfin : sampledAnisotropicIntensityENNReal f h C A ≠ ⊤)
    (hchar : sampledAnisotropicIntensityENNReal f h C A =
      discreteClosedExitThresholdENNReal (forwardFlow f h) C A)
    (hgt : sampledAnisotropicIntensity f h C A < h * r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ x₀ ∈ A, ∃ e : ℕ → E,
      (∀ k < N, gauge C (e k) < h * r) ∧ (∀ k < N, e k ∈ (h * r) • C) ∧
        boundedNoiseOrbit (forwardFlow f h) x₀ e N ∉ basin f A := by
  have hhr_pos : 0 < h * r := ENNReal.toReal_nonneg.trans_lt hgt
  have hchar_strict : sampledAnisotropicIntensityENNReal f h C A =
      discreteAnisotropicExitThresholdENNReal (forwardFlow f h) C A :=
    hchar.trans (discreteAnisotropicExitThresholdENNReal_eq_closed (forwardFlow f h) hC A).symm
  have hlt_enn : discreteAnisotropicExitThresholdENNReal (forwardFlow f h) C A <
      ENNReal.ofReal (h * r) :=
    hchar_strict ▸ (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr hgt
  obtain ⟨w, ⟨ρ, hρ_pos, hw_eq, N, hN, x_seq, hx0, hstep, hxN⟩, hw_lt⟩ := sInf_lt_iff.mp hlt_enn
  subst hw_eq
  have hρ_lt : ρ < h * r := (ENNReal.ofReal_lt_ofReal_iff hhr_pos).mp hw_lt
  let e : ℕ → E := fun k ↦ x_seq (k + 1) - forwardFlow f h (x_seq k)
  have horb : ∀ n ≤ N, boundedNoiseOrbit (forwardFlow f h) (x_seq 0) e n = x_seq n := by
    intro n hn; induction n with
    | zero => simp
    | succ k ih =>
      rw [boundedNoiseOrbit_succ, ih (Nat.le_of_succ_le hn)]
      exact add_sub_cancel (forwardFlow f h (x_seq k)) (x_seq (k + 1))
  refine ⟨N, hN, x_seq 0, hx0, e, fun k hk ↦ (hstep k hk).trans hρ_lt,
    fun k hk ↦ (hC.gauge_le_iff hhr_pos).mp ((hstep k hk).trans hρ_lt).le, ?_⟩
  rw [horb N le_rfl, ← discreteBasin_forwardFlow_eq_basin hlip hf hA hh]; exact hxN

/-- Corollary of `exists_escaping_word_of_gt_sampledAnisotropicIntensity` replacing finite-exit
characterization with subcritical compact confinement (`∃ Q, IsCompact Q ∧ ...`). -/
theorem exists_escaping_word_of_gt_sampledAnisotropicIntensity_of_compact_confinement
    [ProperSpace E] {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f)
    {C A : Set E} (hC : IsDisturbanceBody C) (hA : IsAttractor f A) {h r : ℝ} (hh : 0 < h)
    (hfin : sampledAnisotropicIntensityENNReal f h C A ≠ ⊤)
    (hconf : ∃ Q : Set E, IsCompact Q ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      ENNReal.ofReal ρ < discreteAnisotropicExitThresholdENNReal (forwardFlow f h) C A →
      closure (discreteAnisotropicReachableSet (forwardFlow f h) C ρ A) ⊆ Q)
    (hgt : sampledAnisotropicIntensity f h C A < h * r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ x₀ ∈ A, ∃ e : ℕ → E,
      (∀ k < N, gauge C (e k) < h * r) ∧ (∀ k < N, e k ∈ (h * r) • C) ∧
        boundedNoiseOrbit (forwardFlow f h) x₀ e N ∉ basin f A :=
  exists_escaping_word_of_gt_sampledAnisotropicIntensity hlip hf hC hA hh hfin
    (discreteAnisotropicIntensityENNReal_eq_closedExitThreshold hC
      (continuous_forwardFlow_apply hlip hf hh.le)
      (isDiscreteAttractor_forwardFlow hlip hf hA hh) hconf) hgt

end BoundedNoiseThreshold

/-! ## 2. Worst-Case Escape Threshold and Sampling Limit -/

section EscapeThreshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Per-unit-time **anisotropic escape threshold** $r_{\mathrm{esc}, C}(h) := \mu_{h, C}(A) / h$.
-/
def anisotropicEscapeThreshold (f : E → E) (h : ℝ) (C A : Set E) : ℝ :=
  sampledAnisotropicIntensity f h C A / h

theorem anisotropicEscapeThreshold_def (f : E → E) (h : ℝ) (C A : Set E) :
    anisotropicEscapeThreshold f h C A = sampledAnisotropicIntensity f h C A / h := by
  simp [anisotropicEscapeThreshold]

/-- Per-unit-time Euclidean **escape threshold** $r_{\mathrm{esc}}(h) := \mu_h(A) / h$. -/
def escapeThreshold (f : E → E) (h : ℝ) (A : Set E) : ℝ := sampledIntensity f h A / h

theorem escapeThreshold_def (f : E → E) (h : ℝ) (A : Set E) :
    escapeThreshold f h A = sampledIntensity f h A / h := by simp [escapeThreshold]

@[simp, grind =] theorem anisotropicEscapeThreshold_closedBall_one (f : E → E) (h : ℝ)
    (A : Set E) :
    anisotropicEscapeThreshold f h (closedBall (0 : E) 1) A = escapeThreshold f h A := by
  rw [anisotropicEscapeThreshold_def, escapeThreshold_def,
    sampledAnisotropicIntensity_closedBall_one]

/-- Identification of $r_{\mathrm{esc}, C}(h)$ with the supremum of uniformly safe disturbance
rates $r \ge 0$ for which all trajectories starting in `A` with kicks in $(h r) C$ remain in a
common compact subset of the basin. -/
theorem anisotropicEscapeThreshold_eq_sSup_safeRates [ProperSpace E]
    {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {C A : Set E}
    (hC : IsDisturbanceBody C) (hA : IsAttractor f A) {h : ℝ} (hh : 0 < h)
    (hpos : 0 < sampledAnisotropicIntensity f h C A)
    (hfin : sampledAnisotropicIntensityENNReal f h C A ≠ ⊤)
    (hchar : sampledAnisotropicIntensityENNReal f h C A =
      discreteClosedExitThresholdENNReal (forwardFlow f h) C A) :
    anisotropicEscapeThreshold f h C A = sSup { r : ℝ | 0 ≤ r ∧
      ∃ K : Set E, CompactlyContained K (discreteBasin (forwardFlow f h) A) ∧
        ∀ x₀ ∈ A, ∀ ξ : ℕ → E, (∀ k : ℕ, ξ k ∈ (h * r) • C) →
          ∀ n : ℕ, boundedNoiseOrbit (forwardFlow f h) x₀ ξ n ∈ K } := by
  let S : Set ℝ := { r : ℝ | 0 ≤ r ∧
    ∃ K : Set E, CompactlyContained K (discreteBasin (forwardFlow f h) A) ∧
      ∀ x₀ ∈ A, ∀ ξ : ℕ → E, (∀ k : ℕ, ξ k ∈ (h * r) • C) →
        ∀ n : ℕ, boundedNoiseOrbit (forwardFlow f h) x₀ ξ n ∈ K }
  have h0_mem : (0 : ℝ) ∈ S := by
    obtain ⟨K, hK, hsafe⟩ := exists_compact_safety_of_lt_discreteAnisotropicIntensity hC le_rfl hpos
    exact ⟨le_rfl, K, hK, fun x₀ hx₀ ξ hξ n ↦
      hsafe x₀ hx₀ ξ (fun k ↦ by simpa only [mul_zero] using hξ k) n⟩
  have hle_of_mem : ∀ r ∈ S, r ≤ anisotropicEscapeThreshold f h C A := fun r hr ↦ by
    by_contra! hgt
    obtain ⟨N, _, x₀, hx₀, e, _, he_mem, he_esc⟩ :=
      exists_escaping_word_of_gt_sampledAnisotropicIntensity hlip hf hC hA hh hfin hchar
        ((div_lt_iff₀' hh).mp hgt)
    obtain ⟨_, K, hK, hsafe⟩ := hr
    let e' : ℕ → E := fun k ↦ if k < N then e k else 0
    have horb' : boundedNoiseOrbit (forwardFlow f h) x₀ e' N =
        boundedNoiseOrbit (forwardFlow f h) x₀ e N := by
      suffices h_eq : ∀ n ≤ N,
          boundedNoiseOrbit (forwardFlow f h) x₀ e' n =
            boundedNoiseOrbit (forwardFlow f h) x₀ e n from h_eq N le_rfl
      intro n hn; induction n with
      | zero => simp
      | succ k ih =>
        have hkN : k < N := hn
        rw [boundedNoiseOrbit_succ, boundedNoiseOrbit_succ, ih (Nat.le_of_succ_le hn)]
        simp [e', hkN]
    exact he_esc (horb' ▸ discreteBasin_forwardFlow_eq_basin hlip hf hA hh ▸
      hK.subset (hsafe x₀ hx₀ e' (fun k ↦ by
        dsimp [e']; split_ifs with hk
        · exact he_mem k hk
        · exact ⟨0, hC.zero_mem, smul_zero (h * r)⟩) N))
  have hbdd : BddAbove S := ⟨anisotropicEscapeThreshold f h C A, hle_of_mem⟩
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
    (csSup_le ⟨0, h0_mem⟩ hle_of_mem)
  rcases le_or_gt r 0 with hr_np | hr_pos
  · exact hr_np.trans (le_csSup hbdd h0_mem)
  · obtain ⟨K, hK, hsafe⟩ := exists_compact_safety_of_lt_discreteAnisotropicIntensity hC
      (mul_nonneg hh.le hr_pos.le) ((lt_div_iff₀' hh).mp hr)
    exact le_csSup hbdd ⟨hr_pos.le, K, hK, hsafe⟩

section SamplingThreshold
variable [ProperSpace E]

/-- **Euclidean bounded-noise escape threshold bounds**: under the hypotheses of exact sampling,
$\frac{\mu(A)}{1 + L h} \le r_{\mathrm{esc}}(h) \le \frac{\alpha_h(\mu(A))}{h}$. -/
theorem escapeThreshold_bounds {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {A : Set E}
    (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    continuousIntensity f A / (1 + (L : ℝ) * h) ≤ escapeThreshold f h A ∧
      escapeThreshold f h A ≤ alphaStep L h (continuousIntensity f A) / h := by
  obtain ⟨hlow, hupp⟩ := sampledIntensity_bounds hf hA hfin hh
  rw [escapeThreshold_def]
  refine ⟨(le_div_iff₀' hh).mpr ?_, div_le_div_of_nonneg_right hupp hh.le⟩
  calc h * (continuousIntensity f A / (1 + (L : ℝ) * h))
    _ = h * continuousIntensity f A / (1 + (L : ℝ) * h) := by ring
    _ ≤ sampledIntensity f h A := hlow

/-- **Euclidean per-unit-time escape threshold bounds when $L > 0$**:
$\frac{\mu(A)}{1 + L h} \le r_{\mathrm{esc}}(h) \le \mu(A) \frac{e^{L h} - 1}{L h}$. -/
theorem escapeThreshold_bounds_of_pos {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hL : 0 < (L : ℝ)) {A : Set E} (hA : IsAttractor f A)
    (hfin : continuousIntensityENNReal f A ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    continuousIntensity f A / (1 + (L : ℝ) * h) ≤ escapeThreshold f h A ∧
      escapeThreshold f h A ≤
        continuousIntensity f A * ((Real.exp ((L : ℝ) * h) - 1) / ((L : ℝ) * h)) :=
  sampledIntensity_div_bounds_of_pos hf hL hA hfin hh

/-- **Small-step convergence of the Euclidean escape threshold**:
$\lim_{h \downarrow 0} r_{\mathrm{esc}}(h) = \mu(A)$. -/
theorem tendsto_escapeThreshold {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {A : Set E}
    (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) :
    Tendsto (fun h ↦ escapeThreshold f h A) (𝓝[>] 0) (𝓝 (continuousIntensity f A)) :=
  tendsto_sampledIntensity_div hf hA hfin

/-- **First-order convergence rate of the Euclidean escape threshold**:
$r_{\mathrm{esc}}(h) - \mu(A) = O(h)$ as $h \to 0^+$. -/
theorem escapeThreshold_sub_isBigO_id {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {A : Set E}
    (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) :
    (fun h ↦ escapeThreshold f h A - continuousIntensity f A) =O[𝓝[>] 0] id :=
  sampledIntensity_div_sub_isBigO_id hf hA hfin

/-- **Anisotropic bounded-noise escape threshold bounds**: for a disturbance body `C` with
$\rho\,\overline{B_1(0)} \subseteq C \subseteq R\,\overline{B_1(0)}$ (`0 < ρ ≤ R`),
$\frac{\mu_C(A)}{1 + L_C h} \le r_{\mathrm{esc}, C}(h) \le \frac{\alpha_h^{L_C}(\mu_C(A))}{h}$
where $L_C = L (R / \rho)$. -/
theorem anisotropicEscapeThreshold_bounds {C : Set E} (hC : IsDisturbanceBody C) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hρC : ρ • closedBall (0 : E) 1 ⊆ C)
    (hCR : C ⊆ R • closedBall (0 : E) 1) {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {A : Set E} (hA : IsAttractor f A) (hfin : anisotropicIntensityENNReal f C A ≠ ⊤)
    {h : ℝ} (hh : 0 < h) :
    anisotropicIntensity f C A / (1 + ((L : ℝ) * (R / ρ)) * h) ≤
        anisotropicEscapeThreshold f h C A ∧
      anisotropicEscapeThreshold f h C A ≤
        alphaStep ((L : ℝ) * (R / ρ)) h (anisotropicIntensity f C A) / h := by
  obtain ⟨hlow, hupp⟩ := sampledAnisotropicIntensity_bounds hC hρ hρR hρC hCR hf hA hfin hh
  rw [anisotropicEscapeThreshold_def]
  refine ⟨(le_div_iff₀' hh).mpr ?_, div_le_div_of_nonneg_right hupp hh.le⟩
  calc h * (anisotropicIntensity f C A / (1 + ((L : ℝ) * (R / ρ)) * h))
    _ = h * anisotropicIntensity f C A / (1 + ((L : ℝ) * (R / ρ)) * h) := by ring
    _ ≤ sampledAnisotropicIntensity f h C A := hlow

/-- **Small-step convergence of the anisotropic escape threshold**:
$\lim_{h \downarrow 0} r_{\mathrm{esc}, C}(h) = \mu_C(A)$. -/
theorem tendsto_anisotropicEscapeThreshold {C : Set E} (hC : IsDisturbanceBody C) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hρC : ρ • closedBall (0 : E) 1 ⊆ C)
    (hCR : C ⊆ R • closedBall (0 : E) 1) {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {A : Set E} (hA : IsAttractor f A) (hfin : anisotropicIntensityENNReal f C A ≠ ⊤) :
    Tendsto (fun h ↦ anisotropicEscapeThreshold f h C A) (𝓝[>] 0)
      (𝓝 (anisotropicIntensity f C A)) :=
  tendsto_sampledAnisotropicIntensity_div hC hρ hρR hρC hCR hf hA hfin

/-- **First-order convergence rate of the anisotropic escape threshold**:
$r_{\mathrm{esc}, C}(h) - \mu_C(A) = O(h)$ as $h \to 0^+$. -/
theorem anisotropicEscapeThreshold_sub_isBigO_id {C : Set E} (hC : IsDisturbanceBody C) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hρC : ρ • closedBall (0 : E) 1 ⊆ C)
    (hCR : C ⊆ R • closedBall (0 : E) 1) {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {A : Set E} (hA : IsAttractor f A) (hfin : anisotropicIntensityENNReal f C A ≠ ⊤) :
    (fun h ↦ anisotropicEscapeThreshold f h C A - anisotropicIntensity f C A) =O[𝓝[>] 0] id :=
  sampledAnisotropicIntensity_div_sub_isBigO_id hC hρ hρR hρC hCR hf hA hfin

end SamplingThreshold
end EscapeThreshold

/-! ## 3. Probabilistic Escape and Uniform Exit Minorization -/

section ProbabilisticEscape

section ExitTime
variable {E : Type*}

/-- Discrete first-exit time $\tau_D(X) := \inf\{k \ge 0 : X_k \notin D\}$ in `ℕ∞`. -/
def discreteExitTime (D : Set E) (X : ℕ → E) : ℕ∞ :=
  sInf { t : ℕ∞ | ∃ k : ℕ, t = (k : ℕ∞) ∧ X k ∉ D }

theorem discreteExitTime_def (D : Set E) (X : ℕ → E) :
    discreteExitTime D X = sInf { t : ℕ∞ | ∃ k : ℕ, t = (k : ℕ∞) ∧ X k ∉ D } := by
  simp [discreteExitTime]

private lemma discreteExitTime_eq_hittingAfter (D : Set E) (X : ℕ → E) :
    discreteExitTime D X = hittingAfter (fun k (ω : ℕ → E) ↦ ω k) Dᶜ 0 X := by
  classical
  rw [discreteExitTime_def]
  change sInf { t : WithTop ℕ | ∃ k : ℕ, t = (k : WithTop ℕ) ∧ X k ∉ D } =
    hittingAfter (fun k (ω : ℕ → E) ↦ ω k) Dᶜ 0 X
  rw [hittingAfter]
  split_ifs with h
  · refine le_antisymm ?_ (le_sInf fun _ ⟨k, hk_eq, hk⟩ ↦
      hk_eq ▸ Nat.cast_le.mpr (Nat.sInf_le ⟨Nat.zero_le k, hk⟩))
    obtain ⟨k, _, hk⟩ := h
    exact sInf_le ⟨sInf { i : ℕ | 0 ≤ i ∧ X i ∉ D }, rfl,
      (Nat.sInf_mem (s := { i : ℕ | 0 ≤ i ∧ X i ∉ D }) ⟨k, Nat.zero_le k, hk⟩).2⟩
  · push Not at h
    have hemp : { t : WithTop ℕ | ∃ k : ℕ, t = (k : WithTop ℕ) ∧ X k ∉ D } = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro k _; exact h k (Nat.zero_le k)
    rw [hemp, sInf_empty]

@[simp, grind =] theorem discreteExitTime_le_coe_iff {D : Set E} {X : ℕ → E} {N : ℕ} :
    discreteExitTime D X ≤ (N : ℕ∞) ↔ ∃ k ≤ N, X k ∉ D := by
  rw [discreteExitTime_eq_hittingAfter]
  exact hittingAfter_bot_le_iff (u := fun k (ω : ℕ → E) ↦ ω k) (s := Dᶜ) (i := N) (ω := X)

@[simp, grind =] theorem coe_lt_discreteExitTime_iff {D : Set E} {X : ℕ → E} {N : ℕ} :
    (N : ℕ∞) < discreteExitTime D X ↔ ∀ k ≤ N, X k ∈ D := by
  rw [← not_le, discreteExitTime_le_coe_iff]; push Not; rfl

theorem measurableSet_discreteExitTime_le [MeasurableSpace E] {D : Set E} (hD : MeasurableSet D)
    (N : ℕ) : MeasurableSet { ω : ℕ → E | discreteExitTime D ω ≤ (N : ℕ∞) } := by
  simp_rw [discreteExitTime_le_coe_iff]
  have hset : { ω : ℕ → E | ∃ k ≤ N, ω k ∉ D } =
      ⋃ k ∈ Finset.range (N + 1), (fun ω ↦ ω k) ⁻¹' Dᶜ := by ext ω; simp
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun k _ ↦ hD.compl.preimage (measurable_pi_apply k)

theorem isStoppingTime_discreteExitTime [MeasurableSpace E] {D : Set E} (hD : MeasurableSet D) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E)) (discreteExitTime D) := by
  have heq : discreteExitTime D = hittingAfter (fun k (ω : ℕ → E) ↦ ω k) Dᶜ 0 := by
    ext ω; exact discreteExitTime_eq_hittingAfter D ω
  rw [heq]; exact Adapted.isStoppingTime_hittingAfter Filtration.adapted_piLE hD.compl

theorem measurable_discreteExitTime [MeasurableSpace E] {D : Set E} (hD : MeasurableSet D) :
    Measurable (discreteExitTime D) := by
  have hstop := measurableSet_discreteExitTime_le hD
  refine measurable_to_countable' fun t ↦ ?_
  induction t using ENat.recTopCoe with
  | top =>
    have hcompl : discreteExitTime D ⁻¹' {⊤} =
        (⋃ n : ℕ, { ω : ℕ → E | discreteExitTime D ω ≤ (n : ℕ∞) })ᶜ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
      refine ⟨fun htop ⟨n, hn⟩ ↦ absurd (htop ▸ hn) (not_le_of_gt (ENat.natCast_lt_top n)),
        fun hnot ↦ ?_⟩
      by_contra hne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne; exact hnot ⟨n, by rw [hn]⟩
    rw [hcompl]; exact (MeasurableSet.iUnion hstop).compl
  | coe n =>
    cases n with
    | zero =>
      have heq : discreteExitTime D ⁻¹' {((0 : ℕ) : ℕ∞)} =
          { ω : ℕ → E | discreteExitTime D ω ≤ ((0 : ℕ) : ℕ∞) } := by ext ω; simp
      rw [heq]; exact hstop 0
    | succ n =>
      have heq : discreteExitTime D ⁻¹' {((n + 1 : ℕ) : ℕ∞)} =
          { ω : ℕ → E | discreteExitTime D ω ≤ ((n + 1 : ℕ) : ℕ∞) } \
            { ω : ℕ → E | discreteExitTime D ω ≤ (n : ℕ∞) } := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
        refine ⟨fun h ↦ ⟨by simp [h], fun hle ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        · rw [h] at hle; exact absurd hle (not_le_of_gt (Nat.cast_lt.mpr (Nat.lt_succ_self n)))
        · have hgt : (n : ℕ∞) < discreteExitTime D ω := lt_of_not_ge h2
          rcases ENat.ne_top_iff_exists.mp
              (lt_of_le_of_lt h1 (ENat.natCast_lt_top (n + 1))).ne with ⟨m, hm⟩
          rw [← hm] at h1 hgt ⊢
          have hm1 : m ≤ n + 1 := Nat.cast_le.mp h1
          have hm2 : n < m := Nat.cast_lt.mp hgt
          have : m = n + 1 := by omega
          rw [this]
      rw [heq]; exact (hstop (n + 1)).diff (hstop n)

end ExitTime

section PositiveProbEscape
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω}

/-- **Positive-probability escape from a robust escaping word**: if `F` is continuous, `eStar` is
an interior escaping word in `((h * r) • C)^N` whose endpoint lies in `interior Dᶜ`, and the
kicks `ξ k` are independent with `Measure.support (P.map (ξ k)) = (h * r) • C`, then exit in at
most `N` steps occurs with strictly positive probability. -/
theorem pos_prob_exit_of_robust_escaping_word
    {F : E → E} (hF : Continuous F) {C D : Set E} {h r : ℝ} {N : ℕ} (_hN : 1 ≤ N)
    {x₀ : E} (eStar : Fin N → E)
    (heStar_int : ∀ k : Fin N, eStar k ∈ interior ((h * r) • C))
    (hcross : boundedNoiseOrbit F x₀
      (fun k ↦ if hk : k < N then eStar ⟨k, hk⟩ else 0) N ∈ interior Dᶜ)
    {ξ : ℕ → Ω → E} (hindep : ProbabilityTheory.iIndepFun ξ P) (hξm : ∀ k, Measurable (ξ k))
    (hsupp : ∀ k < N, (P.map (ξ k)).support = (h * r) • C) :
    0 < P { ω | discreteExitTime D (boundedNoiseOrbit F x₀ (fun k ↦ ξ k ω)) ≤ (N : ℕ∞) } := by
  let Φ : (Fin N → E) → E := fun w ↦
    boundedNoiseOrbit F x₀ (fun k ↦ if hk : k < N then w ⟨k, hk⟩ else 0) N
  have hmem_open : Φ ⁻¹' interior Dᶜ ∈ 𝓝 eStar :=
    (isOpen_interior.preimage ((continuous_boundedNoiseOrbit_fin hF N).comp
      (continuous_const.prodMk continuous_id))).mem_nhds hcross
  rw [nhds_pi, Filter.mem_pi'] at hmem_open
  obtain ⟨I, V, hV_nhds, hV_sub⟩ := hmem_open
  let U : ℕ → Set E := fun k ↦
    if hk : k < N then interior (V ⟨k, hk⟩ ∩ interior ((h * r) • C)) else univ
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦ by
    dsimp [U]; split_ifs <;> [exact isOpen_interior; exact isOpen_univ]
  have heStar_U : ∀ k : Fin N, eStar k ∈ U k.1 := fun k ↦ by
    change eStar k ∈ dite (k.1 < N) _ _; rw [dite_eq_left k.2]
    exact mem_interior.mpr ⟨interior (V k) ∩ interior ((h * r) • C),
      inter_subset_inter_left _ interior_subset, isOpen_interior.inter isOpen_interior,
      mem_interior_iff_mem_nhds.mpr (hV_nhds k), heStar_int k⟩
  have hpos_k : ∀ k ∈ Finset.range N, 0 < P (ξ k ⁻¹' U k) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hpos_map : 0 < (P.map (ξ k)) (U k) :=
      (Measure.mem_support_iff_forall (μ := P.map (ξ k)) (eStar ⟨k, hk⟩)).mp
        (hsupp k hk ▸ interior_subset (heStar_int ⟨k, hk⟩)) (U k)
        ((hU_open k).mem_nhds (heStar_U ⟨k, hk⟩))
    rwa [Measure.map_apply (hξm k) (hU_open k).measurableSet] at hpos_map
  have hinter_pos : 0 < P (⋂ k ∈ Finset.range N, ξ k ⁻¹' U k) := by
    rw [hindep.meas_biInter fun k _ ↦ ⟨U k, (hU_open k).measurableSet, rfl⟩, pos_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun k hk ↦ (hpos_k k hk).ne'
  refine hinter_pos.trans_le (measure_mono fun ω hω ↦ ?_)
  simp only [mem_iInter, Finset.mem_range, mem_preimage] at hω
  have hw_mem : (fun k : Fin N ↦ ξ k.1 ω) ∈ (I : Set (Fin N)).pi V := fun k _ ↦ by
    have hk := hω k.1 k.2; change ξ k.1 ω ∈ dite (k.1 < N) _ _ at hk
    rw [dite_eq_left k.2] at hk; exact (interior_subset hk).1
  have horb_eq : ∀ n ≤ N, boundedNoiseOrbit F x₀ (fun k ↦ ξ k ω) n =
      boundedNoiseOrbit F x₀ (fun k ↦ if hk : k < N then ξ k ω else 0) n := by
    intro n hn; induction n with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := hn
      rw [boundedNoiseOrbit_succ, boundedNoiseOrbit_succ, ih (Nat.le_of_succ_le hn),
        dite_eq_left hkN]
  exact discreteExitTime_le_coe_iff.mpr
    ⟨N, le_rfl, horb_eq N le_rfl ▸ interior_subset (hV_sub hw_mem)⟩

end PositiveProbEscape

section MarkovEscape
section ShiftHelpers
variable {E : Type*}

private lemma discreteExitTime_add_left_le_iff {D : Set E} {ω : ℕ → E} {n N : ℕ} :
    ((n + N : ℕ) : ℕ∞) < discreteExitTime D ω ↔
      (n : ℕ∞) < discreteExitTime D ω ∧
        (N : ℕ∞) < discreteExitTime D ((TauCeti.Probability.shift E)^[n] ω) := by
  simp only [coe_lt_discreteExitTime_iff, TauCeti.Probability.shift_iterate_apply]
  refine ⟨fun h ↦ ⟨fun k hk ↦ h k (hk.trans (Nat.le_add_right n N)),
    fun k hk ↦ h (k + n) (by omega)⟩, fun ⟨h1, h2⟩ k hk ↦ ?_⟩
  by_cases hkn : k ≤ n
  · exact h1 k hkn
  · rw [show k = (k - n) + n by omega]; exact h2 (k - n) (by omega)

private lemma discreteExitTime_gt_succ_mul_iff {D : Set E} {ω : ℕ → E} {m N : ℕ} :
    (((m + 1) * N : ℕ) : ℕ∞) < discreteExitTime D ω ↔
      ((m * N : ℕ) : ℕ∞) < discreteExitTime D ω ∧
        (N : ℕ∞) < discreteExitTime D ((TauCeti.Probability.shift E)^[m * N] ω) := by
  rw [Nat.add_mul, one_mul]; exact discreteExitTime_add_left_le_iff

end ShiftHelpers

variable {E : Type*} [MeasurableSpace E]

/-- Under uniform `N`-step exit minorization on a path-confined Borel region `R`, the minorization
probability `p` satisfies `p ≤ 1`. -/
theorem le_one_of_uniform_exit_minorization {κ : Kernel E E} [IsMarkovKernel κ]
    {D R : Set E} {N : ℕ} {p : ℝ} (hxR : R.Nonempty)
    (hmin : ∀ x ∈ R, ENNReal.ofReal p ≤
      (κ.markovChainKernel x) { ω | discreteExitTime D ω ≤ (N : ℕ∞) }) : p ≤ 1 := by
  obtain ⟨x, hx⟩ := hxR
  exact ENNReal.ofReal_le_one.mp
    ((hmin x hx).trans ((measure_mono (subset_univ _)).trans_eq measure_univ))

/-- **Geometric exit-time tail decay**: under uniform `N`-step exit minorization `≥ p` on `R` and
a.s. confinement in `R` before exit,
`(κ.markovChainKernel x) {m * N < τ_D} ≤ ENNReal.ofReal ((1 - p)^m)`. -/
theorem markovChainKernel_exit_tail_le_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {D R : Set E} (hD : MeasurableSet D) (_hR : MeasurableSet R) {N : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hmin : ∀ x ∈ R, ENNReal.ofReal p ≤
      (κ.markovChainKernel x) { ω | discreteExitTime D ω ≤ (N : ℕ∞) })
    (hconf : ∀ x ∈ R, ∀ᵐ ω ∂(κ.markovChainKernel x),
      ∀ k : ℕ, (k : ℕ∞) < discreteExitTime D ω → ω k ∈ R)
    {x : E} (hx : x ∈ R) (m : ℕ) :
    (κ.markovChainKernel x) { ω | ((m * N : ℕ) : ℕ∞) < discreteExitTime D ω } ≤
      ENNReal.ofReal ((1 - p) ^ m) := by
  induction m with
  | zero =>
    simp only [zero_mul, pow_zero, ENNReal.ofReal_one]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  | succ m ih =>
    let Px : Measure (ℕ → E) := κ.markovChainKernel x
    have hPx_eq : Px = TauCeti.Probability.markovChainLaw (Measure.dirac x) κ :=
      Kernel.markovChainKernel_apply κ x
    let A : Set (ℕ → E) := { ω | ((m * N : ℕ) : ℕ∞) < discreteExitTime D ω }
    let B : Set (ℕ → E) := { ω | (N : ℕ∞) < discreteExitTime D ω }
    have hB_meas : MeasurableSet B := by
      have hcomp : B = { ω | discreteExitTime D ω ≤ (N : ℕ∞) }ᶜ := by ext ω; simp [B]
      rw [hcomp]; exact (measurableSet_discreteExitTime_le hD N).compl
    have hA_meas_fil : MeasurableSet[Filtration.piLE (m * N)] A :=
      (show MeasurableSet[Filtration.piLE (m * N)]
        { ω : ℕ → E | ((m * N : ℕ) : WithTop ℕ) < discreteExitTime D ω } from
        (isStoppingTime_discreteExitTime hD).measurableSet_gt (m * N))
    have hA_meas : MeasurableSet A := Filtration.le _ (m * N) _ hA_meas_fil
    have hsurv : ∀ y ∈ R, (κ.markovChainKernel y) B ≤ ENNReal.ofReal (1 - p) := fun y hy ↦ by
      have hcomp : B = { ω | discreteExitTime D ω ≤ (N : ℕ∞) }ᶜ := by ext ω; simp [B]
      rw [hcomp, measure_compl (measurableSet_discreteExitTime_le hD N) (measure_ne_top _ _),
        measure_univ, ENNReal.ofReal_sub 1 hp0.le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left (hmin y hy) 1
    have hsplit : { ω | (((m + 1) * N : ℕ) : ℕ∞) < discreteExitTime D ω } =
        A ∩ ((TauCeti.Probability.shift E)^[m * N] ⁻¹' B) := by
      ext ω; exact discreteExitTime_gt_succ_mul_iff
    have hcond := Measure.condExp_indicator_shift_iterate_markovChainLaw
      (Measure.dirac x) κ (m * N) hB_meas
    have hreal : Px.real (A ∩ ((TauCeti.Probability.shift E)^[m * N] ⁻¹' B)) =
        ∫ ω in A, (κ.markovChainKernel (ω (m * N))).real B ∂Px := by
      have hLHS : Px.real (A ∩ ((TauCeti.Probability.shift E)^[m * N] ⁻¹' B)) =
          ∫ ω in A,
            ((TauCeti.Probability.shift E)^[m * N] ⁻¹' B).indicator (1 : (ℕ → E) → ℝ) ω ∂Px := by
        rw [setIntegral_indicator (hB_meas.preimage (TauCeti.Probability.measurable_shift_iterate
          (m * N))), Pi.one_def, setIntegral_const, smul_eq_mul, mul_one, inter_comm]
      rw [hLHS]
      have hLaw := setIntegral_condExp (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ E))
        (m * N)) ((integrable_const (1 : ℝ)).indicator
          (hB_meas.preimage (TauCeti.Probability.measurable_shift_iterate (m * N))))
        hA_meas_fil (μ := TauCeti.Probability.markovChainLaw (Measure.dirac x) κ)
      rw [← hPx_eq] at hLaw hcond
      change ∫ ω in A,
          ((TauCeti.Probability.shift E)^[m * N] ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂Px =
        ∫ ω in A, (κ.markovChainKernel (ω (m * N))).real B ∂Px
      rw [← hLaw]
      exact setIntegral_congr_ae hA_meas (hcond.mono fun ω hω _ ↦
        hω.trans (by rw [Kernel.markovChainKernel_apply]))
    have hreal_nn : Px.real (A ∩ ((TauCeti.Probability.shift E)^[m * N] ⁻¹' B)) ≤
        (1 - p) * Px.real A := by
      rw [hreal]
      have hle_ae : ∀ᵐ ω ∂Px.restrict A, (κ.markovChainKernel (ω (m * N))).real B ≤ 1 - p := by
        rw [ae_restrict_iff' hA_meas]
        refine (hconf x hx).mono fun ω hω hωA ↦ ?_
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (hsurv (ω (m * N)) (hω (m * N) hωA))).trans_eq
          (ENNReal.toReal_ofReal (sub_nonneg.mpr hp1))
      have hint1 : Integrable (fun ω ↦ (κ.markovChainKernel (ω (m * N))).real B)
          (Px.restrict A) := Integrable.of_bound
        ((Kernel.measurable_coe κ.markovChainKernel hB_meas).comp
          (measurable_pi_apply (m * N))).ennreal_toReal.aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real]))
      refine (setIntegral_mono_ae_restrict hint1 (integrable_const _) hle_ae).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    have hle_pow :
        Px.real (A ∩ ((TauCeti.Probability.shift E)^[m * N] ⁻¹' B)) ≤ (1 - p) ^ (m + 1) := by
      have hih_real : Px.real A ≤ (1 - p) ^ m := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ih
        rwa [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp1) m)] at this
      calc Px.real (A ∩ ((TauCeti.Probability.shift E)^[m * N] ⁻¹' B))
        _ ≤ (1 - p) * Px.real A := hreal_nn
        _ ≤ (1 - p) * (1 - p) ^ m := mul_le_mul_of_nonneg_left hih_real (sub_nonneg.mpr hp1)
        _ = (1 - p) ^ (m + 1) := (pow_succ' (1 - p) m).symm
    change Px { ω | (((m + 1) * N : ℕ) : ℕ∞) < discreteExitTime D ω } ≤
      ENNReal.ofReal ((1 - p) ^ (m + 1))
    rw [hsplit, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hle_pow

/-- **Real-valued geometric exit-time tail decay**:
`(κ.markovChainKernel x).real {m * N < τ_D} ≤ (1 - p) ^ m`. -/
theorem markovChainKernel_exit_tail_real_le_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {D R : Set E} (hD : MeasurableSet D) (hR : MeasurableSet R) {N : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hmin : ∀ x ∈ R, ENNReal.ofReal p ≤
      (κ.markovChainKernel x) { ω | discreteExitTime D ω ≤ (N : ℕ∞) })
    (hconf : ∀ x ∈ R, ∀ᵐ ω ∂(κ.markovChainKernel x),
      ∀ k : ℕ, (k : ℕ∞) < discreteExitTime D ω → ω k ∈ R)
    {x : E} (hx : x ∈ R) (m : ℕ) :
    (κ.markovChainKernel x).real { ω | ((m * N : ℕ) : ℕ∞) < discreteExitTime D ω } ≤
      (1 - p) ^ m := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (markovChainKernel_exit_tail_le_pow hD hR hp0 hp1 hmin hconf hx m)
  rwa [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp1) m)] at h

/-- **Almost-sure finite exit time** under uniform `N`-step exit minorization (`N ≥ 1`):
`(κ.markovChainKernel x) { ω | discreteExitTime D ω < ⊤ } = 1`. -/
theorem markovChainKernel_exit_ae_lt_top {κ : Kernel E E} [IsMarkovKernel κ]
    {D R : Set E} (hD : MeasurableSet D) (hR : MeasurableSet R) {N : ℕ} (_hN : 1 ≤ N)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hmin : ∀ x ∈ R, ENNReal.ofReal p ≤
      (κ.markovChainKernel x) { ω | discreteExitTime D ω ≤ (N : ℕ∞) })
    (hconf : ∀ x ∈ R, ∀ᵐ ω ∂(κ.markovChainKernel x),
      ∀ k : ℕ, (k : ℕ∞) < discreteExitTime D ω → ω k ∈ R)
    {x : E} (hx : x ∈ R) :
    (κ.markovChainKernel x) { ω | discreteExitTime D ω < ⊤ } = 1 := by
  let Px : Measure (ℕ → E) := κ.markovChainKernel x
  have htop_eq : { ω | discreteExitTime D ω = ⊤ } ⊆
      ⋂ m : ℕ, { ω | ((m * N : ℕ) : ℕ∞) < discreteExitTime D ω } := fun ω hω ↦ by
    simp only [mem_iInter, mem_ofPred_eq] at hω ⊢
    intro m; rw [hω]; exact ENat.natCast_lt_top (m * N)
  have hnull : Px { ω | discreteExitTime D ω = ⊤ } = 0 := by
    refine le_antisymm ?_ bot_le
    have hpow_lim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 - p) ^ m)) atTop (𝓝 0) := by
      have h1p : Tendsto (fun m : ℕ ↦ (1 - p) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1) (by linarith)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1p)
    exact ge_of_tendsto hpow_lim (Eventually.of_forall fun m ↦
      (measure_mono (htop_eq.trans (iInter_subset _ m))).trans
        (markovChainKernel_exit_tail_le_pow hD hR hp0 hp1 hmin hconf hx m))
  have hcompl : { ω | discreteExitTime D ω < ⊤ } = { ω | discreteExitTime D ω = ⊤ }ᶜ := by
    ext ω; simp [lt_top_iff_ne_top]
  have hmeas_top : MeasurableSet { ω | discreteExitTime D ω = ⊤ } :=
    (measurable_discreteExitTime hD) (measurableSet_singleton ⊤)
  change Px { ω | discreteExitTime D ω < ⊤ } = 1
  rw [hcompl, measure_compl hmeas_top (measure_ne_top _ _), measure_univ, hnull, tsub_zero]

/-- **Upper bound on expected exit time** under uniform `N`-step exit minorization (`N ≥ 1`):
$\mathbb{E}_x[\tau_D] \le N / p$. -/
theorem markovChainKernel_lintegral_exit_le {κ : Kernel E E} [IsMarkovKernel κ]
    {D R : Set E} (hD : MeasurableSet D) (hR : MeasurableSet R) {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hmin : ∀ x ∈ R, ENNReal.ofReal p ≤
      (κ.markovChainKernel x) { ω | discreteExitTime D ω ≤ (N : ℕ∞) })
    (hconf : ∀ x ∈ R, ∀ᵐ ω ∂(κ.markovChainKernel x),
      ∀ k : ℕ, (k : ℕ∞) < discreteExitTime D ω → ω k ∈ R)
    {x : E} (hx : x ∈ R) :
    ∫⁻ ω, (discreteExitTime D ω : ℝ≥0∞) ∂(κ.markovChainKernel x) ≤
      ENNReal.ofReal ((N : ℝ) / p) := by
  let S : ℕ → Set (ℕ → E) := fun m ↦ { ω | ((m * N : ℕ) : ℕ∞) < discreteExitTime D ω }
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦ by
    have hcomp : S m = { ω | discreteExitTime D ω ≤ ((m * N : ℕ) : ℕ∞) }ᶜ := by ext ω; simp [S]
    rw [hcomp]; exact (measurableSet_discreteExitTime_le hD (m * N)).compl
  have hpt : ∀ ω : ℕ → E,
      (discreteExitTime D ω : ℝ≥0∞) ≤ ∑' m : ℕ, (N : ℝ≥0∞) * (S m).indicator 1 ω := by
    intro ω
    rcases eq_or_ne (discreteExitTime D ω) ⊤ with hτ | hne
    · have h1 : ∀ m : ℕ, (S m).indicator (1 : (ℕ → E) → ℝ≥0∞) ω = 1 := fun m ↦
        indicator_of_mem
          (show ω ∈ S m by simp only [S, mem_ofPred_eq, hτ]; exact ENat.natCast_lt_top _) _
      simp_rw [h1, mul_one]
      rw [hτ, ENat.toENNReal_top,
        ENNReal.tsum_const_eq_top_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
    · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hne
      have hτ : discreteExitTime D ω = (t : ℕ∞) := ht.symm
      let q : ℕ := (t + N - 1) / N
      have hdiv : t + N - 1 = N * q + (t + N - 1) % N := (Nat.div_add_mod (t + N - 1) N).symm
      have hmod : (t + N - 1) % N < N := Nat.mod_lt _ (by omega)
      have hNq_comm : N * q = q * N := Nat.mul_comm N q
      have ht_le : t ≤ q * N := by omega
      have hfin : ∑ m ∈ Finset.range q, (N : ℝ≥0∞) * (S m).indicator 1 ω =
          ((q * N : ℕ) : ℝ≥0∞) := by
        have hind : ∀ m ∈ Finset.range q, (S m).indicator (1 : (ℕ → E) → ℝ≥0∞) ω = 1 :=
          fun m hm ↦ by
          rw [Finset.mem_range] at hm
          have hmul_le : (m + 1) * N ≤ q * N := Nat.mul_le_mul_right N hm
          have hqN : q * N ≤ t + N - 1 := by omega
          have h1 : (m + 1) * N = m * N + N := by ring
          have hlt : m * N < t := by omega
          exact indicator_of_mem
            (show ω ∈ S m by simp only [S, mem_ofPred_eq, hτ]; exact Nat.cast_lt.mpr hlt) _
        calc ∑ m ∈ Finset.range q, (N : ℝ≥0∞) * (S m).indicator 1 ω
          _ = ∑ _ ∈ Finset.range q, (N : ℝ≥0∞) :=
              Finset.sum_congr rfl fun m hm ↦ by rw [hind m hm, mul_one]
          _ = ((q * N : ℕ) : ℝ≥0∞) := by simp [Finset.sum_const, nsmul_eq_mul]
      calc (discreteExitTime D ω : ℝ≥0∞) = ((t : ℕ∞) : ℝ≥0∞) := by rw [hτ]
        _ = (t : ℝ≥0∞) := ENat.toENNReal_coe t
        _ ≤ ((q * N : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr ht_le
        _ = ∑ m ∈ Finset.range q, (N : ℝ≥0∞) * (S m).indicator 1 ω := hfin.symm
        _ ≤ ∑' m : ℕ, (N : ℝ≥0∞) * (S m).indicator 1 ω := sum_le_tsum (Finset.range q)
  have hmeas_term : ∀ m : ℕ, AEMeasurable (fun ω ↦ (N : ℝ≥0∞) * (S m).indicator 1 ω)
      (κ.markovChainKernel x) := fun m ↦
    (measurable_const.mul (measurable_one.indicator (hS_meas m))).aemeasurable
  calc ∫⁻ ω, (discreteExitTime D ω : ℝ≥0∞) ∂(κ.markovChainKernel x)
    _ ≤ ∫⁻ ω, (∑' m : ℕ, (N : ℝ≥0∞) * (S m).indicator 1 ω) ∂(κ.markovChainKernel x) :=
        lintegral_mono hpt
    _ = ∑' m : ℕ, (N : ℝ≥0∞) * (κ.markovChainKernel x) (S m) := by
        rw [lintegral_tsum hmeas_term]
        exact tsum_congr fun m ↦ by
          rw [lintegral_const_mul _ (measurable_one.indicator (hS_meas m)),
            lintegral_indicator_one (hS_meas m)]
    _ ≤ ∑' m : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal ((1 - p) ^ m) :=
        tsum_le_tsum fun m ↦ mul_le_mul_right
          (markovChainKernel_exit_tail_le_pow hD hR hp0 hp1 hmin hconf hx m) _
    _ = (N : ℝ≥0∞) * ∑' m : ℕ, (ENNReal.ofReal (1 - p)) ^ m := by
        rw [ENNReal.tsum_mul_left]
        exact congrArg ((N : ℝ≥0∞) * ·)
          (tsum_congr fun m ↦ ENNReal.ofReal_pow (sub_nonneg.mpr hp1) m)
    _ = (N : ℝ≥0∞) * (1 - ENNReal.ofReal (1 - p))⁻¹ := by rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((N : ℝ) / p) := by
        have hsub : 1 - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hp1)]; congr 1; ring
        rw [hsub, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_inv_of_pos hp0,
          ← ENNReal.ofReal_mul N.cast_nonneg, div_eq_mul_inv]

/-- Canonical Markov transition kernel `additiveNoiseKernel F ν` for the perturbed recurrence
$X_{k+1} = F(X_k) + \xi_k$ with i.i.d. noise law `ν`. -/
def additiveNoiseKernel [Add E] (F : E → E) (_hF : Measurable F)
    (ν : Measure E) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E ν).map (fun p : E × E ↦ F p.1 + p.2)

instance [Add E] [MeasurableAdd₂ E] {F : E → E} (hF : Measurable F) (ν : Measure E)
    [IsProbabilityMeasure ν] : IsMarkovKernel (additiveNoiseKernel F hF ν) := by
  dsimp [additiveNoiseKernel]
  exact Kernel.IsMarkovKernel.map _ ((hF.comp measurable_fst).add measurable_snd)

theorem additiveNoiseKernel_apply [Add E] [MeasurableAdd₂ E] (F : E → E) (hF : Measurable F)
    (ν : Measure E) [SFinite ν] (x : E) :
    additiveNoiseKernel F hF ν x = ν.map (fun z ↦ F x + z) := by
  dsimp [additiveNoiseKernel]
  have hm : Measurable (fun p : E × E ↦ F p.1 + p.2) :=
    (hF.comp measurable_fst).add measurable_snd
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  ext s hs
  rw [Measure.map_apply hm hs, Measure.map_apply (measurable_const_add (F x)) hs,
    Measure.prod_apply (hs.preimage hm)]
  have heq : ∀ y : E, ν (Prod.mk y ⁻¹' ((fun p : E × E ↦ F p.1 + p.2) ⁻¹' s)) =
      ν ((fun z ↦ F y + z) ⁻¹' s) := fun _ ↦ rfl
  simp_rw [heq]
  exact lintegral_dirac' x (measurable_measure_prodMk_left (hs.preimage hm))

/-- Concrete non-degenerate scalar instantiation verifying joint satisfiability of the uniform
exit minorization hypotheses on $D = R = (-1/2, 1/2)$ with contraction $F(x) = \frac{1}{2} x$ and
uniform noise on $[-1, 1]$ (`N = 1`, `p = 1/8`). -/
theorem scalar_contraction_uniform_exit_witness :
    ∃ (κ : Kernel ℝ ℝ) (_ : IsMarkovKernel κ) (D R : Set ℝ)
      (_ : MeasurableSet D) (_ : MeasurableSet R) (N : ℕ) (_ : 1 ≤ N) (p : ℝ)
      (_ : 0 < p) (_ : p ≤ 1),
      (∀ x ∈ R, ENNReal.ofReal p ≤
        (κ.markovChainKernel x) { ω | discreteExitTime D ω ≤ (N : ℕ∞) }) ∧
      (∀ x ∈ R, ∀ᵐ ω ∂(κ.markovChainKernel x),
        ∀ k : ℕ, (k : ℕ∞) < discreteExitTime D ω → ω k ∈ R) ∧
      (∀ x ∈ R, (κ.markovChainKernel x) { ω | discreteExitTime D ω < ⊤ } = 1 ∧
        ∫⁻ ω, (discreteExitTime D ω : ℝ≥0∞) ∂(κ.markovChainKernel x) ≤
          ENNReal.ofReal ((N : ℝ) / p)) := by
  let F : ℝ → ℝ := fun x ↦ x / 2
  have hF : Measurable F := measurable_id.div_const 2
  let ν : Measure ℝ := ProbabilityTheory.cond volume (Icc (-1 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc]; norm_num) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let κ : Kernel ℝ ℝ := additiveNoiseKernel F hF ν
  let D : Set ℝ := Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
  let R : Set ℝ := Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
  have hD_meas : MeasurableSet D := isOpen_Ioo.measurableSet
  have hmin : ∀ x ∈ R, ENNReal.ofReal (1 / 8 : ℝ) ≤
      (κ.markovChainKernel x) { ω | discreteExitTime D ω ≤ ((1 : ℕ) : ℕ∞) } := by
    intro x hx
    have hpow1 : (κ.markovChainKernel x).map (fun ω ↦ ω 1) = κ x := by
      have happ := congrArg (fun k : Kernel ℝ ℝ ↦ k x) (Kernel.markovChainKernel_map_eval κ 1)
      rwa [Kernel.map_apply _ (measurable_pi_apply 1), pow_one] at happ
    have hmeas1 : (κ.markovChainKernel x) ((fun ω : ℕ → ℝ ↦ ω 1) ⁻¹' Dᶜ) = κ x Dᶜ := by
      rw [← hpow1, Measure.map_apply (measurable_pi_apply 1) hD_meas.compl]
    refine le_trans ?_ ((measure_mono fun ω hω ↦
      discreteExitTime_le_coe_iff.mpr ⟨1, le_rfl, hω⟩).trans' hmeas1.ge)
    rw [additiveNoiseKernel_apply F hF ν x,
      Measure.map_apply (measurable_const_add (F x)) hD_meas.compl]
    dsimp only [ν]; rw [ProbabilityTheory.cond_apply measurableSet_Icc]
    have hIcc_vol : volume (Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by rw [Real.volume_Icc]; norm_num
    have hsub_ic : Icc (3 / 4 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 ∩ (fun z ↦ F x + z) ⁻¹' Dᶜ := fun z hz ↦ by
      have hFx_gt : -(1 / 4 : ℝ) < F x := by dsimp [F]; linarith [hx.1]
      refine ⟨⟨by linarith [hz.1], hz.2⟩, fun hzD ↦ ?_⟩
      have hzD2 : F x + z < 1 / 2 := hzD.2; linarith [hz.1]
    have hvol_quarter : ENNReal.ofReal (1 / 4 : ℝ) ≤
        volume (Icc (-1 : ℝ) 1 ∩ (fun z ↦ F x + z) ⁻¹' Dᶜ) :=
      (by rw [Real.volume_Icc]; norm_num :
        ENNReal.ofReal (1 / 4 : ℝ) = volume (Icc (3 / 4 : ℝ) 1)).trans_le (measure_mono hsub_ic)
    calc ENNReal.ofReal (1 / 8 : ℝ)
      _ = (ENNReal.ofReal 2)⁻¹ * ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; norm_num
      _ ≤ (volume (Icc (-1 : ℝ) 1))⁻¹ *
            volume (Icc (-1 : ℝ) 1 ∩ (fun z ↦ F x + z) ⁻¹' Dᶜ) := by rw [hIcc_vol]; gcongr
  have hconf : ∀ x ∈ R, ∀ᵐ ω ∂(κ.markovChainKernel x),
      ∀ k : ℕ, (k : ℕ∞) < discreteExitTime D ω → ω k ∈ R := fun x _ ↦
    Eventually.of_forall fun ω k hk ↦ coe_lt_discreteExitTime_iff.mp hk k le_rfl
  refine ⟨κ, inferInstance, D, R, hD_meas, hD_meas, 1, le_rfl, 1 / 8, by norm_num, by norm_num,
    hmin, hconf, fun x hx ↦ ⟨markovChainKernel_exit_ae_lt_top hD_meas hD_meas le_rfl
      (by norm_num) (by norm_num) hmin hconf hx,
      markovChainKernel_lintegral_exit_le hD_meas hD_meas le_rfl
      (by norm_num) (by norm_num) hmin hconf hx⟩⟩

end MarkovEscape
end ProbabilisticEscape

/-! ## 4. Unbounded-Noise Degeneration -/

section UnboundedNoise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [MeasurableSpace E]

/-- **Unbounded-noise tail positivity**: if `μ` assigns positive measure to every nonempty open
set on a nontrivial real normed space, then `0 < μ { z : E | R < ‖z‖ }` for every `R : ℝ`. -/
theorem measure_norm_gt_pos_of_isOpenPosMeasure (μ : Measure E) [μ.IsOpenPosMeasure] (R : ℝ) :
    0 < μ { z : E | R < ‖z‖ } := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let c : ℝ := (max R 0 + 1) / ‖u‖
  refine (isOpen_lt continuous_const continuous_norm).measure_pos μ ⟨c • u, ?_⟩
  rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by dsimp [c]; positivity)]
  dsimp [c]; rw [div_mul_cancel₀ _ hu_pos.ne']; linarith [le_max_left R 0]

/-- Every bounded set has complement of strictly positive `μ`-measure under `IsOpenPosMeasure`. -/
theorem measure_compl_pos_of_isBounded_of_isOpenPosMeasure (μ : Measure E) [μ.IsOpenPosMeasure]
    {K : Set E} (hK : IsBounded K) : 0 < μ Kᶜ := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : E)
  exact (measure_norm_gt_pos_of_isOpenPosMeasure μ R).trans_le (measure_mono fun z hz hzK ↦
    not_lt_of_ge (mem_closedBall_zero_iff.mp (hR hzK)) hz)

/-- **Unboundedness of support**: no measure with `IsOpenPosMeasure` on a nontrivial real normed
space can have bounded support (provided `[SecondCountableTopology E]`). -/
theorem not_isBounded_support_of_isOpenPosMeasure [SecondCountableTopology E]
    (μ : Measure E) [μ.IsOpenPosMeasure] : ¬ IsBounded μ.support := by
  intro hbdd
  have hpos := measure_compl_pos_of_isBounded_of_isOpenPosMeasure μ hbdd
  rw [Measure.measure_compl_support] at hpos
  exact lt_irrefl 0 hpos

end UnboundedNoise

end Papers.arxiv_2608_02933
