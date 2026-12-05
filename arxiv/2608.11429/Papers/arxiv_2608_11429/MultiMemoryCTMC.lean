module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Sy Mai, Richard J. La, Abdella Battou,
   Abderrahim Amlou, Cory Nunn, "On the Swapping Capacity of a Quantum Repeater",
   arXiv:2608.11429 (v1), https://arxiv.org/abs/2608.11429v1. Original paper licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode); copyright (c) 2026 the author(s).
   Source notice: "Any mention of commercial products in this paper is for information only; it
   does not imply any recommendation or endorsement by NIST. U.S. Government work not protected
   by U.S. copyright." Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or NIST is implied.
   See README.md.
-/

public import PaperLib.Probability.Queueing.DoubleEndedPerishable
public import PaperLib.Probability.Queueing.PerishableBirthDeath

/-!
# Multiple-Memory Quantum Repeater CTMC and Fast-Reset Birth–Death Models

Formalization of Section IV-C and
Section VI-B (memory multiplexing) of Van Sy Mai, Richard J. La, Abdella Battou, Abderrahim Amlou,
and Cory Nunn, *On the Swapping Capacity of a Quantum Repeater*, arXiv:2608.11429v1, under
standard Lean axioms.

## Main declarations

- **CTMC setup**: `repeaterCTMCGenerator`, `repeater_occ_eq_max`,
  `mem_doubleEndedQueueState_iff_occ_le`, `isMarkovGenerator_repeaterCTMCGenerator`,
  `isIrreducible_offDiagPart_repeaterCTMCGenerator`.
- **Steady state (Lemma 1)**: `repeater_isCTMCGlobalBalance_iff`,
  `eq_of_repeater_balance_eq_zero`, `existsUnique_repeater_balance_linear_system`,
  `lemma1_ctmc_steady_state`.
- **CTMC throughput (Theorem 2)**: `swapTriggerSet0`, `swapTriggerSet1`, `ctmcThroughput`,
  `ctmcThroughput_eq_transition_flux`, `sum_pairingCount_flow_balance`,
  `theorem2_ctmc_throughput`, `ctmcThroughput_nonneg`, `ctmcThroughput_pos`.
- **Fast-reset BDP (Corollary 1)**: `repeaterBDPGenerator`, `repeaterBDPStationary`, `bdpE0`,
  `bdpE1`, `bdpThroughput`, `repeaterBDPGenerator_eq_fastReset_sum`,
  `isReversibleMeasure_repeaterBDPStationary`, `repeaterBDPStationary_vecMul_eq_zero`,
  `isCTMCGlobalBalance_repeaterBDPStationary`, `existsUnique_stationary_repeaterBDPGenerator`,
  `corollary1_bdp_throughput`, `corollary1_bdp_throughput_of_stationary`, `tildeAlpha0`,
  `tildeAlpha1`, `bdpThroughput_eq_tildeAlpha`.
- **Memory multiplexing (Section VI-B)**: `muxArrivalRate`, `muxArrivalRate_zero`,
  `muxArrivalRate_self`, `muxArrivalRate_pos`, `muxArrivalRate_antitone`,
  `muxArrivalRate_le_zero`, `section6B_multiplexing_witness`.

## Source correspondence

Corresponds to `Final.tex` (arXiv:2608.11429v1):
- Section IV-C,
  Lemma 1, Theorem 2, Corollary 1,
  and Section VI-B (memory multiplexing).

## Formalization Notes

Two index discrepancies in arXiv:2608.11429v1 are addressed consistently here (with formal
counterexamples in `Papers/arxiv_2608_11429/Errata.lean`):
1. Table I shifts expiration and reset rate subscripts to
   1-based indices (`|n|\theta_1`, `n\theta_2`, `m_1\mu_1`, `m_2\mu_2`) instead of the 0-based
   indices `0, 1` in the model text and Corollary 1; `repeaterCTMCGenerator` uses 0-based rates.
2. The change of variables following Corollary 1 prints
   `\tilde{\alpha}_i = (\lambda_{i|0}/\lambda_{1-i|0}) E_{1-i}`, swapping indices relative to the
   subsequent throughput display; `tildeAlpha0` and `tildeAlpha1` use the consistent definitions
   `\tilde{\alpha}_0 = (\lambda_{1|0}/\lambda_{0|0}) E_0` and
   `\tilde{\alpha}_1 = (\lambda_{0|0}/\lambda_{1|0}) E_1`.
-/

@[expose] public section

namespace Papers.arxiv_2608_11429

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Repeater CTMC model, occupancies, and irreducibility -/

section RepeaterCTMCSetup

/-- Continuous-time Markov generator matrix of the multiple-memory quantum repeater on
`DoubleEndedQueueState K₀ K₁`, parameterized by mean holding times `W₀, W₁`, mean reset delays
`T₀, T₁`, and mean swapping time `T_swp` (using 0-based queue indices matching the model text
rather than the 1-based subscript shift in the transition table). -/
noncomputable def repeaterCTMCGenerator (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ T₀ T₁ T_swp : ℝ) :
    Matrix (DoubleEndedQueueState K₀ K₁) (DoubleEndedQueueState K₀ K₁) ℝ :=
  doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹

/-- Definitional expansion of `repeaterCTMCGenerator`. -/
theorem repeaterCTMCGenerator_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ T₀ T₁ T_swp : ℝ) :
    repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp =
      doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹ := rfl

/-- Queue occupancies satisfy `N₀ = max(0, -n) + m_p + m₀` and `N₁ = max(0, n) + m_p + m₁`. -/
theorem repeater_occ_eq_max {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    (occ0 s : ℤ) = max 0 (-netQueue s) + pairingCount s + resetCount0 s ∧
      (occ1 s : ℤ) = max 0 (netQueue s) + pairingCount s + resetCount1 s :=
  ⟨occ0_eq_max s, occ1_eq_max s⟩

/-- Equivalence between the `DoubleEndedQueueState K₀ K₁` subtype condition and the integer
capacity bounds `max(0, -n) + m_p + m₀ ≤ K₀` and `max(0, n) + m_p + m₁ ≤ K₁`. -/
theorem mem_doubleEndedQueueState_iff_occ_le (K₀ K₁ : ℕ) (n : ℤ) (mₚ m₀ m₁ : ℕ) :
    (Int.natAbs (min n 0) + mₚ + m₀ ≤ K₀ ∧ Int.natAbs (max n 0) + mₚ + m₁ ≤ K₁) ↔
      (max 0 (-n) + (mₚ : ℤ) + (m₀ : ℤ) ≤ (K₀ : ℤ) ∧
       max 0 n + (mₚ : ℤ) + (m₁ : ℤ) ≤ (K₁ : ℤ)) := by
  rcases le_total n 0 with hn | hn
  · have := Int.ofNat_natAbs_of_nonpos hn
    rw [min_eq_left hn, max_eq_right hn, max_eq_right (by omega : (0 : ℤ) ≤ -n),
      max_eq_left hn, Int.natAbs_zero]; omega
  · have := Int.natAbs_of_nonneg hn
    rw [min_eq_right hn, max_eq_left hn, max_eq_left (by omega : -n ≤ (0 : ℤ)),
      max_eq_right hn, Int.natAbs_zero]; omega

/-- `repeaterCTMCGenerator` is a conservative Markov generator under nonnegative active arrival
rates and positive mean holding, reset, and swapping times. -/
theorem isMarkovGenerator_repeaterCTMCGenerator (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ T₀ T₁ T_swp : ℝ) (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hTswp : 0 < T_swp) :
    (repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp).IsMarkovGenerator :=
  isMarkovGenerator_doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹
    hlam₀ hlam₁ (inv_pos.mpr hW₀).le (inv_pos.mpr hW₁).le (inv_pos.mpr hT₀).le
    (inv_pos.mpr hT₁).le (inv_pos.mpr hTswp).le

/-- When `0 < K₀ + K₁` and all active arrival rates and mean times are strictly positive, the
off-diagonal part of `repeaterCTMCGenerator` is irreducible. -/
theorem isIrreducible_offDiagPart_repeaterCTMCGenerator {K₀ K₁ : ℕ} (hK : 0 < K₀ + K₁)
    (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ T₀ T₁ T_swp : ℝ)
    (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hTswp : 0 < T_swp) :
    (repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp).offDiagPart.IsIrreducible :=
  isIrreducible_offDiagPart_doubleEndedQueueGenerator hK lam₀ lam₁ W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹
    hlam₀ hlam₁ (inv_pos.mpr hW₀) (inv_pos.mpr hW₁) (inv_pos.mpr hT₀)
    (inv_pos.mpr hT₁) (inv_pos.mpr hTswp)

end RepeaterCTMCSetup

/-! ### 2. Steady-state distribution, linear balance uniqueness, and ergodicity -/

section SteadyState

private lemma isProbDist_single_one {S : Type*} [Fintype S] [DecidableEq S] (s : S) :
    IsProbDist (Pi.single s (1 : ℝ)) :=
  ⟨fun u ↦ by by_cases h : u = s <;> simp [h], by simp⟩

private lemma single_one_vecMul_apply {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (s t : S) : (Pi.single s (1 : ℝ) ᵥ* A) t = A s t := by
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single s
    (fun u _ hus ↦ by simp [Pi.single_eq_of_ne hus]) (fun h ↦ (h (Finset.mem_univ s)).elim)]
  simp

/-- Equivalence between `IsCTMCGlobalBalance` and the stationary probability balance equations
for `repeaterCTMCGenerator`. -/
theorem repeater_isCTMCGlobalBalance_iff (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ T₀ T₁ T_swp : ℝ) (π : DoubleEndedQueueState K₀ K₁ → ℝ) :
    IsCTMCGlobalBalance (repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp) π ↔
      IsProbDist π ∧ π ᵥ* repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp = 0 := by
  have hrow := sum_doubleEndedQueueGenerator_row K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹
  rw [repeaterCTMCGenerator_def, isCTMCGlobalBalance_iff_vecMul_eq_zero hrow π]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.1, h1.2⟩, h2⟩⟩

/-- Any two normalized solutions of `\pi Q = 0`, `\sum_s \pi_s = 1` for `repeaterCTMCGenerator`
under strictly positive rates are equal without pre-assuming nonnegativity. -/
theorem eq_of_repeater_balance_eq_zero {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    {W₀ W₁ T₀ T₁ T_swp : ℝ} (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hTswp : 0 < T_swp)
    {π₁ π₂ : DoubleEndedQueueState K₀ K₁ → ℝ}
    (h₁ : π₁ ᵥ* repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp = 0)
    (h₂ : π₂ ᵥ* repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp = 0)
    (hs₁ : ∑ s : DoubleEndedQueueState K₀ K₁, π₁ s = 1)
    (hs₂ : ∑ s : DoubleEndedQueueState K₀ K₁, π₂ s = 1) : π₁ = π₂ := by
  by_cases hK : 0 < K₀ + K₁
  · exact (isMarkovGenerator_repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp
      (fun k hk ↦ (hlam₀ k hk).le) (fun k hk ↦ (hlam₁ k hk).le) hW₀ hW₁ hT₀ hT₁ hTswp
      ).eq_of_vecMul_eq_zero_of_isIrreducible
      (isIrreducible_offDiagPart_repeaterCTMCGenerator hK lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp
        hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hTswp) h₁ h₂ hs₁ hs₂
  · have hK0 : K₀ = 0 := by omega
    have hK1 : K₁ = 0 := by omega
    subst hK0 hK1
    have := subsingleton_doubleEndedQueueState_zero_zero
    have hv : ∀ f : DoubleEndedQueueState 0 0 → ℝ, (∑ u, f u = 1) → f default = 1 := fun f hf ↦ by
      rw [← hf, Finset.sum_eq_single default
        (fun t _ hts ↦ (hts (Subsingleton.elim t default)).elim) (by simp)]
    ext s; rw [Subsingleton.elim s default, hv π₁ hs₁, hv π₂ hs₂]

/-- Existence, uniqueness, strict positivity, global balance, and pointwise ergodic semigroup
convergence of the steady-state distribution of the multiple-memory repeater CTMC under strictly
positive arrival rates and mean holding, reset, and swapping times. -/
theorem lemma1_ctmc_steady_state (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ T₀ T₁ T_swp : ℝ)
    (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hTswp : 0 < T_swp) :
    ∃! π : DoubleEndedQueueState K₀ K₁ → ℝ,
      π ᵥ* repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp = 0 ∧
      (∑ s : DoubleEndedQueueState K₀ K₁, π s = 1) ∧
      (∀ s : DoubleEndedQueueState K₀ K₁, 0 < π s) ∧
      IsCTMCGlobalBalance (repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp) π ∧
      (∀ s t' : DoubleEndedQueueState K₀ K₁,
        Tendsto (fun t : ℝ ↦
          NormedSpace.exp (t • repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp) s t')
          atTop (𝓝 (π t'))) := by
  obtain ⟨π, ⟨hprob, hstat, hbal, hpos, herg⟩, _⟩ :=
    existsUnique_stationary_ergodic_doubleEndedQueueGenerator K₀ K₁ lam₀ lam₁
      W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹ hlam₀ hlam₁
      (inv_pos.mpr hW₀) (inv_pos.mpr hW₁) (inv_pos.mpr hT₀) (inv_pos.mpr hT₁) (inv_pos.mpr hTswp)
  refine ⟨π, ⟨hstat, hprob.2, hpos, hbal, fun s t' ↦
    (herg (Pi.single s (1 : ℝ)) (isProbDist_single_one s) t').congr fun t ↦
      single_one_vecMul_apply
        (NormedSpace.exp (t • repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp)) s t'⟩,
    fun π' ⟨hstat', hsum', _⟩ ↦
      eq_of_repeater_balance_eq_zero hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hTswp hstat' hstat hsum' hprob.2⟩

/-- The linear balance system `\pi Q = 0`, `\sum_s \pi_s = 1` of the multiple-memory repeater
CTMC has a unique solution under strictly positive arrival rates and mean times. -/
theorem existsUnique_repeater_balance_linear_system (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ T₀ T₁ T_swp : ℝ) (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hT₀ : 0 < T₀) (hT₁ : 0 < T₁) (hTswp : 0 < T_swp) :
    ∃! π : DoubleEndedQueueState K₀ K₁ → ℝ,
      π ᵥ* repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp = 0 ∧
      ∑ s : DoubleEndedQueueState K₀ K₁, π s = 1 := by
  obtain ⟨π, ⟨hstat, hsum, _⟩, _⟩ := lemma1_ctmc_steady_state K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp
    hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hTswp
  exact ⟨π, ⟨hstat, hsum⟩, fun π' ⟨hstat', hsum'⟩ ↦
    eq_of_repeater_balance_eq_zero hlam₀ hlam₁ hW₀ hW₁ hT₀ hT₁ hTswp hstat' hstat hsum' hsum⟩

end SteadyState

/-! ### 3. Swap-triggering sets, flow balance, and CTMC throughput -/

section CTMCThroughput

/-- Repeater CTMC states with waiting link-`0` pairs (`n < 0`) and available link-`1` memory
(`N₁ < K₁`), where a link-`1` arrival triggers entanglement swapping. -/
def swapTriggerSet0 (K₀ K₁ : ℕ) : Finset (DoubleEndedQueueState K₀ K₁) :=
  Finset.univ.filter fun s ↦ s.1.1 < 0 ∧ occ1 s < K₁

/-- Repeater CTMC states with waiting link-`1` pairs (`n > 0`) and available link-`0` memory
(`N₀ < K₀`), where a link-`0` arrival triggers entanglement swapping. -/
def swapTriggerSet1 (K₀ K₁ : ℕ) : Finset (DoubleEndedQueueState K₀ K₁) :=
  Finset.univ.filter fun s ↦ 0 < s.1.1 ∧ occ0 s < K₀

/-- Membership characterization for `swapTriggerSet0`. -/
@[simp, grind =] theorem mem_swapTriggerSet0 {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    s ∈ swapTriggerSet0 K₀ K₁ ↔ s.1.1 < 0 ∧ occ1 s < K₁ := by simp [swapTriggerSet0]

/-- Membership characterization for `swapTriggerSet1`. -/
@[simp, grind =] theorem mem_swapTriggerSet1 {K₀ K₁ : ℕ} (s : DoubleEndedQueueState K₀ K₁) :
    s ∈ swapTriggerSet1 K₀ K₁ ↔ 0 < s.1.1 ∧ occ0 s < K₀ := by simp [swapTriggerSet1]

/-- The swap-triggering sets `swapTriggerSet0` and `swapTriggerSet1` are disjoint. -/
theorem disjoint_swapTriggerSet0_swapTriggerSet1 (K₀ K₁ : ℕ) :
    Disjoint (swapTriggerSet0 K₀ K₁) (swapTriggerSet1 K₀ K₁) :=
  Finset.disjoint_left.mpr fun s h0 h1 ↦ by
    have := (mem_swapTriggerSet0 s).mp h0; have := (mem_swapTriggerSet1 s).mp h1; omega

/-- End-to-end entanglement swapping throughput of the multiple-memory repeater CTMC for swap
success probability `q` and state distribution `π`. -/
def ctmcThroughput (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (π : DoubleEndedQueueState K₀ K₁ → ℝ) : ℝ :=
  q * ((∑ s ∈ swapTriggerSet0 K₀ K₁, π s * lam₁ (occ1 s)) +
    (∑ s ∈ swapTriggerSet1 K₀ K₁, π s * lam₀ (occ0 s)))

/-- Definitional expansion of `ctmcThroughput`. -/
theorem ctmcThroughput_def (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (π : DoubleEndedQueueState K₀ K₁ → ℝ) :
    ctmcThroughput q K₀ K₁ lam₀ lam₁ π =
      q * ((∑ s ∈ swapTriggerSet0 K₀ K₁, π s * lam₁ (occ1 s)) +
        (∑ s ∈ swapTriggerSet1 K₀ K₁, π s * lam₀ (occ0 s))) := rfl

private lemma arr0_match_feasible {K₀ K₁ : ℕ} {s : DoubleEndedQueueState K₀ K₁}
    (hn : 0 < s.1.1) (hocc : occ0 s < K₀) :
    Int.natAbs (min (s.1.1 - 1) 0) + (s.1.2.1 + 1) + s.1.2.2.1 ≤ K₀ ∧
      Int.natAbs (max (s.1.1 - 1) 0) + (s.1.2.1 + 1) + s.1.2.2.2 ≤ K₁ := by
  have h0 := occ0_def s ▸ hocc; have h1 := s.2.2
  rw [min_eq_right hn.le, Int.natAbs_zero] at h0; rw [max_eq_left hn.le] at h1
  rw [min_eq_right (by omega : (0 : ℤ) ≤ s.1.1 - 1), Int.natAbs_zero,
    max_eq_left (by omega : (0 : ℤ) ≤ s.1.1 - 1)]
  have := Int.natAbs_of_nonneg hn.le; have := Int.natAbs_of_nonneg (by omega : 0 ≤ s.1.1 - 1)
  omega

private lemma arr1_match_feasible {K₀ K₁ : ℕ} {s : DoubleEndedQueueState K₀ K₁}
    (hn : s.1.1 < 0) (hocc : occ1 s < K₁) :
    Int.natAbs (min (s.1.1 + 1) 0) + (s.1.2.1 + 1) + s.1.2.2.1 ≤ K₀ ∧
      Int.natAbs (max (s.1.1 + 1) 0) + (s.1.2.1 + 1) + s.1.2.2.2 ≤ K₁ := by
  have h0 := s.2.1; have h1 := occ1_def s ▸ hocc
  rw [min_eq_left hn.le] at h0; rw [max_eq_right hn.le, Int.natAbs_zero] at h1
  rw [min_eq_left (by omega : s.1.1 + 1 ≤ 0),
    max_eq_right (by omega : s.1.1 + 1 ≤ 0), Int.natAbs_zero]
  have := Int.ofNat_natAbs_of_nonpos hn.le
  have := Int.ofNat_natAbs_of_nonpos (by omega : s.1.1 + 1 ≤ 0); omega

private lemma sum_queue_ite3_eq {K₀ K₁ : ℕ} (F : Finset (DoubleEndedQueueState K₀ K₁))
    (A B : Prop) [Decidable A] [Decidable B] (target : ℤ × ℕ × ℕ × ℕ) (r : ℝ)
    (hvalid : A → B →
      Int.natAbs (min target.1 0) + target.2.1 + target.2.2.1 ≤ K₀ ∧
      Int.natAbs (max target.1 0) + target.2.1 + target.2.2.2 ≤ K₁)
    (hmem : ∀ t : DoubleEndedQueueState K₀ K₁, t.1 = target → t ∈ F) :
    (∑ t ∈ F, if A ∧ B ∧ t.1 = target then r else 0) = if A ∧ B then r else 0 := by
  split_ifs with h
  · let t₀ : DoubleEndedQueueState K₀ K₁ := ⟨target, hvalid h.1 h.2⟩
    rw [Finset.sum_eq_single t₀
      (fun t _ hne ↦ ite_eq_right_iff.mpr fun ht ↦ (hne (Subtype.ext ht.2.2)).elim)
      (fun h' ↦ (h' (hmem t₀ rfl)).elim)]
    simp [t₀, h.1, h.2]
  · exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun ht ↦ (h ⟨ht.1, ht.2.1⟩).elim

private lemma queue_gen_mul_pair_diff (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ T₀ T₁ T_swp : ℝ)
    (s t : DoubleEndedQueueState K₀ K₁) :
    repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t *
        ((t.1.2.1 : ℝ) - (s.1.2.1 : ℝ)) =
      (if 0 < s.1.1 ∧ occ0 s < K₀ ∧ t.1 = (s.1.1 - 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2)
        then lam₀ (occ0 s) else 0) +
      (if s.1.1 < 0 ∧ occ1 s < K₁ ∧ t.1 = (s.1.1 + 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2)
        then lam₁ (occ1 s) else 0) +
      (if 0 < s.1.2.1 ∧ t.1 = (s.1.1, s.1.2.1 - 1, s.1.2.2.1 + 1, s.1.2.2.2 + 1)
        then -((s.1.2.1 : ℝ) * T_swp⁻¹) else 0) := by
  have hoff : repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t *
        ((t.1.2.1 : ℝ) - (s.1.2.1 : ℝ)) =
      doubleEndedQueueOffDiagRate K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹ s t *
        ((t.1.2.1 : ℝ) - (s.1.2.1 : ℝ)) := by
    by_cases hst : s = t
    · subst hst; simp
    · rw [repeaterCTMCGenerator_def, doubleEndedQueueGenerator_apply_of_ne _ _ _ _ _ _ _ _ _ hst]
  have hz3 : ∀ (A B : Prop) [Decidable A] [Decidable B] (y : ℤ × ℕ × ℕ × ℕ) (r : ℝ),
      y.2.1 = s.1.2.1 →
      (if A ∧ B ∧ t.1 = y then r else 0) * ((t.1.2.1 : ℝ) - (s.1.2.1 : ℝ)) = 0 := by
    intro A B _ _ y r hy
    split_ifs with h
    · rw [h.2.2, hy, sub_self, mul_zero]
    · exact zero_mul _
  have hz2 : ∀ (A : Prop) [Decidable A] (y : ℤ × ℕ × ℕ × ℕ) (r : ℝ), y.2.1 = s.1.2.1 →
      (if A ∧ t.1 = y then r else 0) * ((t.1.2.1 : ℝ) - (s.1.2.1 : ℝ)) = 0 := by
    intro A _ y r hy
    split_ifs with h
    · rw [h.2, hy, sub_self, mul_zero]
    · exact zero_mul _
  have hp3 : ∀ (A B : Prop) [Decidable A] [Decidable B] (y : ℤ × ℕ × ℕ × ℕ) (r : ℝ),
      y.2.1 = s.1.2.1 + 1 →
      (if A ∧ B ∧ t.1 = y then r else 0) * ((t.1.2.1 : ℝ) - (s.1.2.1 : ℝ)) =
        if A ∧ B ∧ t.1 = y then r else 0 := by
    intro A B _ _ y r hy
    split_ifs with h
    · rw [h.2.2, hy, Nat.cast_add, Nat.cast_one]; ring
    · exact zero_mul _
  have hn2 : (if 0 < s.1.2.1 ∧ t.1 = (s.1.1, s.1.2.1 - 1, s.1.2.2.1 + 1, s.1.2.2.2 + 1)
        then (s.1.2.1 : ℝ) * T_swp⁻¹ else 0) * ((t.1.2.1 : ℝ) - (s.1.2.1 : ℝ)) =
      if 0 < s.1.2.1 ∧ t.1 = (s.1.1, s.1.2.1 - 1, s.1.2.2.1 + 1, s.1.2.2.2 + 1)
        then -((s.1.2.1 : ℝ) * T_swp⁻¹) else 0 := by
    split_ifs with h
    · rw [h.2]; dsimp only; rw [Nat.cast_sub (Nat.succ_le_of_lt h.1), Nat.cast_one]; ring
    · simp
  rw [hoff, doubleEndedQueueOffDiagRate_def]; simp only [add_mul]
  rw [hz3 _ _ (s.1.1 - 1, s.1.2.1, s.1.2.2.1, s.1.2.2.2) _ rfl,
    hp3 _ _ (s.1.1 - 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2) _ rfl,
    hz3 _ _ (s.1.1 + 1, s.1.2.1, s.1.2.2.1, s.1.2.2.2) _ rfl,
    hp3 _ _ (s.1.1 + 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2) _ rfl,
    hz2 _ (s.1.1 + 1, s.1.2.1, s.1.2.2.1 + 1, s.1.2.2.2) _ rfl,
    hz2 _ (s.1.1 - 1, s.1.2.1, s.1.2.2.1, s.1.2.2.2 + 1) _ rfl,
    hz2 _ (s.1.1, s.1.2.1, s.1.2.2.1 - 1, s.1.2.2.2) _ rfl,
    hz2 _ (s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2 - 1) _ rfl, hn2]
  simp only [zero_add, add_zero]

private lemma row_swap_initiation_sum (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ T₀ T₁ T_swp : ℝ)
    (s : DoubleEndedQueueState K₀ K₁) :
    (∑ t ∈ Finset.univ.filter (fun t : DoubleEndedQueueState K₀ K₁ ↦ t.1.2.1 = s.1.2.1 + 1),
      repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t) =
      (if 0 < s.1.1 ∧ occ0 s < K₀ then lam₀ (occ0 s) else 0) +
      (if s.1.1 < 0 ∧ occ1 s < K₁ then lam₁ (occ1 s) else 0) := by
  let F := Finset.univ.filter (fun t : DoubleEndedQueueState K₀ K₁ ↦ t.1.2.1 = s.1.2.1 + 1)
  have hcongr : ∀ t ∈ F, repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t =
      (if 0 < s.1.1 ∧ occ0 s < K₀ ∧ t.1 = (s.1.1 - 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2)
        then lam₀ (occ0 s) else 0) +
      (if s.1.1 < 0 ∧ occ1 s < K₁ ∧ t.1 = (s.1.1 + 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2)
        then lam₁ (occ1 s) else 0) := fun t ht ↦ by
    have hm : t.1.2.1 = s.1.2.1 + 1 := (Finset.mem_filter.mp ht).2
    have hdiff : (t.1.2.1 : ℝ) - (s.1.2.1 : ℝ) = 1 := by rw [hm, Nat.cast_add, Nat.cast_one]; ring
    have hz : (if 0 < s.1.2.1 ∧ t.1 = (s.1.1, s.1.2.1 - 1, s.1.2.2.1 + 1, s.1.2.2.2 + 1)
        then -((s.1.2.1 : ℝ) * T_swp⁻¹) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ by
      have := congrArg (fun z : ℤ × ℕ × ℕ × ℕ ↦ z.2.1) h.2; dsimp only at this; omega
    calc repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t
        = _ * ((t.1.2.1 : ℝ) - (s.1.2.1 : ℝ)) := by rw [hdiff, mul_one]
      _ = _ := by rw [queue_gen_mul_pair_diff, hz, add_zero]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
    sum_queue_ite3_eq F (0 < s.1.1) (occ0 s < K₀) (s.1.1 - 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2)
      (lam₀ (occ0 s)) (fun hn hocc ↦ arr0_match_feasible hn hocc)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, by rw [ht]⟩),
    sum_queue_ite3_eq F (s.1.1 < 0) (occ1 s < K₁) (s.1.1 + 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2)
      (lam₁ (occ1 s)) (fun hn hocc ↦ arr1_match_feasible hn hocc)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, by rw [ht]⟩)]

private lemma row_pairingCount_drift (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ T₀ T₁ T_swp : ℝ)
    (s : DoubleEndedQueueState K₀ K₁) :
    (∑ t : DoubleEndedQueueState K₀ K₁,
      repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t * (t.1.2.1 : ℝ)) =
      (if 0 < s.1.1 ∧ occ0 s < K₀ then lam₀ (occ0 s) else 0) +
      (if s.1.1 < 0 ∧ occ1 s < K₁ then lam₁ (occ1 s) else 0) - (s.1.2.1 : ℝ) * T_swp⁻¹ := by
  have hrow : (∑ t : DoubleEndedQueueState K₀ K₁,
      repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t * (s.1.2.1 : ℝ)) = 0 := by
    rw [← Finset.sum_mul, repeaterCTMCGenerator_def, sum_doubleEndedQueueGenerator_row, zero_mul]
  have hs3 : (∑ t : DoubleEndedQueueState K₀ K₁,
      if 0 < s.1.2.1 ∧ t.1 = (s.1.1, s.1.2.1 - 1, s.1.2.2.1 + 1, s.1.2.2.2 + 1)
      then -((s.1.2.1 : ℝ) * T_swp⁻¹) else 0) = -((s.1.2.1 : ℝ) * T_swp⁻¹) := by
    by_cases hm : 0 < s.1.2.1
    · let t₀ : DoubleEndedQueueState K₀ K₁ :=
        ⟨(s.1.1, s.1.2.1 - 1, s.1.2.2.1 + 1, s.1.2.2.2 + 1),
          ⟨by dsimp only; have := s.2.1; omega, by dsimp only; have := s.2.2; omega⟩⟩
      rw [Finset.sum_eq_single t₀
        (fun t _ hne ↦ ite_eq_right_iff.mpr fun ht ↦ (hne (Subtype.ext ht.2)).elim)
        (fun h' ↦ (h' (Finset.mem_univ t₀)).elim)]; simp [t₀, hm]
    · have hm0 : s.1.2.1 = 0 := by omega
      simp [hm0]
  have hshift : (∑ t, repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t * (t.1.2.1 : ℝ)) =
      ∑ t, repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t *
        ((t.1.2.1 : ℝ) - (s.1.2.1 : ℝ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hrow, sub_zero]
  rw [hshift, Finset.sum_congr rfl fun t _ ↦ queue_gen_mul_pair_diff _ _ _ _ _ _ _ _ _ s t,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_queue_ite3_eq Finset.univ (0 < s.1.1) (occ0 s < K₀)
      (s.1.1 - 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2) (lam₀ (occ0 s))
      (fun hn hocc ↦ arr0_match_feasible hn hocc) (fun t _ ↦ Finset.mem_univ t),
    sum_queue_ite3_eq Finset.univ (s.1.1 < 0) (occ1 s < K₁)
      (s.1.1 + 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2) (lam₁ (occ1 s))
      (fun hn hocc ↦ arr1_match_feasible hn hocc) (fun t _ ↦ Finset.mem_univ t),
    hs3, sub_eq_add_neg]

/-- Swap-initiation transition-flux identity: `ctmcThroughput` equals `q` times the stationary
transition flux across all transitions of `repeaterCTMCGenerator` incrementing `m_p`. -/
theorem ctmcThroughput_eq_transition_flux (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ T₀ T₁ T_swp : ℝ) (π : DoubleEndedQueueState K₀ K₁ → ℝ) :
    ctmcThroughput q K₀ K₁ lam₀ lam₁ π =
      q * ∑ s : DoubleEndedQueueState K₀ K₁,
        ∑ t ∈ Finset.univ.filter (fun t : DoubleEndedQueueState K₀ K₁ ↦ t.1.2.1 = s.1.2.1 + 1),
          π s * repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t := by
  rw [ctmcThroughput_def]; congr 1
  rw [add_comm, swapTriggerSet0, swapTriggerSet1, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, row_swap_initiation_sum, mul_add, mul_ite, mul_zero, mul_ite, mul_zero]

/-- Flow-balance identity for active swaps: for any stationary distribution `\pi Q = 0`, the total
swap-initiation rate over `swapTriggerSet0` and `swapTriggerSet1` equals the stationary
swap-completion rate `∑ s, π s * (m_p(s) * T_swp⁻¹)`. -/
theorem sum_pairingCount_flow_balance (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ T₀ T₁ T_swp : ℝ)
    {π : DoubleEndedQueueState K₀ K₁ → ℝ}
    (hπ : π ᵥ* repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp = 0) :
    (∑ s ∈ swapTriggerSet0 K₀ K₁, π s * lam₁ (occ1 s)) +
      (∑ s ∈ swapTriggerSet1 K₀ K₁, π s * lam₀ (occ0 s)) =
      ∑ s : DoubleEndedQueueState K₀ K₁, π s * ((s.1.2.1 : ℝ) * T_swp⁻¹) := by
  have hzero : (∑ s : DoubleEndedQueueState K₀ K₁, ∑ t : DoubleEndedQueueState K₀ K₁,
      π s * repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t * (t.1.2.1 : ℝ)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have ht : (π ᵥ* repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp) t = 0 := by
      rw [hπ]; rfl
    rw [← Finset.sum_mul]; rw [Matrix.vecMul, dotProduct] at ht; rw [ht, zero_mul]
  have hexpand : (∑ s : DoubleEndedQueueState K₀ K₁, ∑ t : DoubleEndedQueueState K₀ K₁,
        π s * repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t * (t.1.2.1 : ℝ)) =
      ((∑ s ∈ swapTriggerSet0 K₀ K₁, π s * lam₁ (occ1 s)) +
        (∑ s ∈ swapTriggerSet1 K₀ K₁, π s * lam₀ (occ0 s))) -
      ∑ s : DoubleEndedQueueState K₀ K₁, π s * ((s.1.2.1 : ℝ) * T_swp⁻¹) := by
    rw [add_comm (∑ s ∈ swapTriggerSet0 K₀ K₁, _), swapTriggerSet0, swapTriggerSet1,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmul : (∑ t, π s * repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t *
        (t.1.2.1 : ℝ)) = π s * ∑ t,
        repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t * (t.1.2.1 : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, row_pairingCount_drift, mul_sub, mul_add, mul_ite, mul_zero, mul_ite, mul_zero]
  linarith

/-- For any stationary distribution `\pi Q = 0`, `ctmcThroughput` equals both `q` times the
stationary swap-initiation transition flux and `q` times the stationary swap-completion rate
`∑ s, π s * (m_p(s) * T_swp⁻¹)`. -/
theorem theorem2_ctmc_throughput (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ T₀ T₁ T_swp : ℝ) {π : DoubleEndedQueueState K₀ K₁ → ℝ}
    (hπ : π ᵥ* repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp = 0) :
    ctmcThroughput q K₀ K₁ lam₀ lam₁ π =
        q * ∑ s : DoubleEndedQueueState K₀ K₁,
          ∑ t ∈ Finset.univ.filter (fun t : DoubleEndedQueueState K₀ K₁ ↦ t.1.2.1 = s.1.2.1 + 1),
            π s * repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp s t ∧
      ctmcThroughput q K₀ K₁ lam₀ lam₁ π =
        q * ∑ s : DoubleEndedQueueState K₀ K₁, π s * ((s.1.2.1 : ℝ) * T_swp⁻¹) :=
  ⟨ctmcThroughput_eq_transition_flux q K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp π, by
    rw [ctmcThroughput_def, sum_pairingCount_flow_balance K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp hπ]⟩

/-- Nonnegativity of `ctmcThroughput` under nonnegative swap probability, weights, and rates. -/
theorem ctmcThroughput_nonneg {q : ℝ} {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    {π : DoubleEndedQueueState K₀ K₁ → ℝ} (hq : 0 ≤ q) (hπ : ∀ s, 0 ≤ π s)
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k) :
    0 ≤ ctmcThroughput q K₀ K₁ lam₀ lam₁ π :=
  mul_nonneg hq (add_nonneg
    (Finset.sum_nonneg fun s hs ↦ mul_nonneg (hπ s) (hlam₁ _ ((mem_swapTriggerSet0 s).mp hs).2))
    (Finset.sum_nonneg fun s hs ↦ mul_nonneg (hπ s) (hlam₀ _ ((mem_swapTriggerSet1 s).mp hs).2)))

/-- Strict positivity of `ctmcThroughput` when `q > 0`, `1 ≤ K₀`, `1 ≤ K₁`, and all state
probabilities and active arrival rates are strictly positive. -/
theorem ctmcThroughput_pos {q : ℝ} {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    {π : DoubleEndedQueueState K₀ K₁ → ℝ} (hq : 0 < q) (hK₀ : 1 ≤ K₀) (hK₁ : 1 ≤ K₁)
    (hπ : ∀ s, 0 < π s) (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k) :
    0 < ctmcThroughput q K₀ K₁ lam₀ lam₁ π := by
  rw [ctmcThroughput_def]
  let s₀ : DoubleEndedQueueState K₀ K₁ := ⟨(-1, 0, 0, 0), ⟨by simp; omega, by simp⟩⟩
  have hs₀ : s₀ ∈ swapTriggerSet0 K₀ K₁ :=
    (mem_swapTriggerSet0 s₀).mpr ⟨by simp [s₀], by simp [s₀]; omega⟩
  have hle : π s₀ * lam₁ (occ1 s₀) ≤ ∑ s ∈ swapTriggerSet0 K₀ K₁, π s * lam₁ (occ1 s) :=
    Finset.single_le_sum
      (fun s hs ↦ mul_nonneg (hπ s).le (hlam₁ _ ((mem_swapTriggerSet0 s).mp hs).2).le) hs₀
  have hpos : 0 < π s₀ * lam₁ (occ1 s₀) :=
    mul_pos (hπ s₀) (hlam₁ _ ((mem_swapTriggerSet0 s₀).mp hs₀).2)
  have hsum1 : 0 ≤ ∑ s ∈ swapTriggerSet1 K₀ K₁, π s * lam₀ (occ0 s) :=
    Finset.sum_nonneg fun s hs ↦ mul_nonneg (hπ s).le (hlam₀ _ ((mem_swapTriggerSet1 s).mp hs).2).le
  exact mul_pos hq (by linarith)

end CTMCThroughput

/-! ### 4. Fast-reset birth–death specialization and repaired change of variables -/

section FastResetBDP

/-- One-dimensional fast-reset birth–death generator matrix on `DoubleEndedBDPState K₀ K₁`. -/
noncomputable def repeaterBDPGenerator (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ) :
    Matrix (DoubleEndedBDPState K₀ K₁) (DoubleEndedBDPState K₀ K₁) ℝ :=
  doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹

/-- Definitional expansion of `repeaterBDPGenerator`. -/
theorem repeaterBDPGenerator_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ) :
    repeaterBDPGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ =
      doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ := rfl

/-- Closed-form stationary probability distribution of the fast-reset birth–death process. -/
noncomputable def repeaterBDPStationary (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ) :
    DoubleEndedBDPState K₀ K₁ → ℝ :=
  doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹

/-- Definitional expansion of `repeaterBDPStationary`. -/
theorem repeaterBDPStationary_def (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ) :
    repeaterBDPStationary K₀ K₁ lam₀ lam₁ W₀ W₁ =
      doubleEndedBDPStationary K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ := rfl

/-- Unnormalized stationary mass `E₀` on negative net-queue states with holding time `W₀`. -/
noncomputable def bdpE0 (K₀ : ℕ) (lam₀ : ℕ → ℝ) (lam₁0 W₀ : ℝ) : ℝ :=
  doubleEndedBDPNegMass K₀ lam₀ lam₁0 W₀⁻¹

/-- Definitional expansion of `bdpE0`. -/
theorem bdpE0_def (K₀ : ℕ) (lam₀ : ℕ → ℝ) (lam₁0 W₀ : ℝ) :
    bdpE0 K₀ lam₀ lam₁0 W₀ = doubleEndedBDPNegMass K₀ lam₀ lam₁0 W₀⁻¹ := rfl

/-- Unnormalized stationary mass `E₁` on positive net-queue states with holding time `W₁`. -/
noncomputable def bdpE1 (K₁ : ℕ) (lam₁ : ℕ → ℝ) (lam₀0 W₁ : ℝ) : ℝ :=
  doubleEndedBDPPosMass K₁ lam₁ lam₀0 W₁⁻¹

/-- Definitional expansion of `bdpE1`. -/
theorem bdpE1_def (K₁ : ℕ) (lam₁ : ℕ → ℝ) (lam₀0 W₁ : ℝ) :
    bdpE1 K₁ lam₁ lam₀0 W₁ = doubleEndedBDPPosMass K₁ lam₁ lam₀0 W₁⁻¹ := rfl

/-- Closed-form fast-reset swapping throughput `q (λ_{1|0} E₀ + λ_{0|0} E₁) / (1 + E₀ + E₁)`. -/
noncomputable def bdpThroughput (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ) : ℝ :=
  q * (lam₁ 0 * bdpE0 K₀ lam₀ (lam₁ 0) W₀ + lam₀ 0 * bdpE1 K₁ lam₁ (lam₀ 0) W₁) /
    (1 + bdpE0 K₀ lam₀ (lam₁ 0) W₀ + bdpE1 K₁ lam₁ (lam₀ 0) W₁)

/-- Definitional expansion of `bdpThroughput`. -/
theorem bdpThroughput_def (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ) :
    bdpThroughput q K₀ K₁ lam₀ lam₁ W₀ W₁ =
      q * (lam₁ 0 * bdpE0 K₀ lam₀ (lam₁ 0) W₀ + lam₀ 0 * bdpE1 K₁ lam₁ (lam₀ 0) W₁) /
        (1 + bdpE0 K₀ lam₀ (lam₁ 0) W₀ + bdpE1 K₁ lam₁ (lam₀ 0) W₁) := rfl

/-- Fast-reset rate-aggregation bridge: for `1 ≤ K₀, 1 ≤ K₁`, every off-diagonal transition rate
of `repeaterBDPGenerator` equals the fiber sum of rates out of `(s.1, 0, 0, 0)` under
`repeaterCTMCGenerator`. -/
theorem repeaterBDPGenerator_eq_fastReset_sum {K₀ K₁ : ℕ} (hK₀ : 1 ≤ K₀) (hK₁ : 1 ≤ K₁)
    (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ T₀ T₁ T_swp : ℝ) {s t : DoubleEndedBDPState K₀ K₁} (hst : s ≠ t) :
    repeaterBDPGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ s t =
      ∑ u ∈ Finset.univ.filter (fun u : DoubleEndedQueueState K₀ K₁ ↦ u.1.1 = t.1),
        repeaterCTMCGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp
          (doubleEndedQueueOfBDP K₀ K₁ s) u :=
  doubleEndedBDPGenerator_eq_fastReset_sum hK₀ hK₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹ T₀⁻¹ T₁⁻¹ T_swp⁻¹ hst

/-- Detailed balance (reversibility) of `repeaterBDPStationary` for `repeaterBDPGenerator`. -/
theorem isReversibleMeasure_repeaterBDPStationary {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {W₀ W₁ : ℝ}
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    IsReversibleMeasure (repeaterBDPGenerator K₀ K₁ lam₀ lam₁ W₀ W₁)
      (repeaterBDPStationary K₀ K₁ lam₀ lam₁ W₀ W₁) := by
  have hrev := isReversibleMeasure_doubleEndedBDPWeight (K₀ := K₀) (K₁ := K₁)
    (lam₀ := lam₀) (lam₁ := lam₁) (θ₀ := W₀⁻¹) (θ₁ := W₁⁻¹)
    (fun k hk ↦ by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
      have := inv_pos.mpr hW₀; nlinarith)
    (fun k hk ↦ by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
      have := inv_pos.mpr hW₁; nlinarith)
  intro s t
  simp only [repeaterBDPGenerator_def, repeaterBDPStationary_def, doubleEndedBDPStationary_def,
    div_eq_mul_inv]
  linear_combination (doubleEndedBDPNormConst K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹)⁻¹ * hrev s t

/-- Global balance `\pi Q_{\mathrm{BDP}} = 0` for `repeaterBDPStationary`. -/
theorem repeaterBDPStationary_vecMul_eq_zero {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {W₀ W₁ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    repeaterBDPStationary K₀ K₁ lam₀ lam₁ W₀ W₁ ᵥ*
      repeaterBDPGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ = 0 :=
  doubleEndedBDPStationary_vecMul_eq_zero hlam₀ hlam₁ hlam₀0 hlam₁0
    (inv_pos.mpr hW₀) (inv_pos.mpr hW₁)

/-- CTMC global balance (`IsCTMCGlobalBalance`) for `repeaterBDPStationary`. -/
theorem isCTMCGlobalBalance_repeaterBDPStationary {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {W₀ W₁ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k)
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    IsCTMCGlobalBalance (repeaterBDPGenerator K₀ K₁ lam₀ lam₁ W₀ W₁)
      (repeaterBDPStationary K₀ K₁ lam₀ lam₁ W₀ W₁) :=
  isCTMCGlobalBalance_doubleEndedBDPStationary hlam₀ hlam₁ hlam₀0 hlam₁0
    (inv_pos.mpr hW₀) (inv_pos.mpr hW₁)

/-- Uniqueness of the stationary distribution of the fast-reset birth–death repeater model under
strictly positive active arrival rates and mean holding times. -/
theorem existsUnique_stationary_repeaterBDPGenerator (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ)
    (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    ∃! π : DoubleEndedBDPState K₀ K₁ → ℝ,
      π ᵥ* repeaterBDPGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ = 0 ∧
      ∑ s : DoubleEndedBDPState K₀ K₁, π s = 1 := by
  have hprob := isProbDist_doubleEndedBDPStationary (K₀ := K₀) (K₁ := K₁)
    (fun k hk ↦ (hlam₀ k hk).le) (fun k hk ↦ (hlam₁ k hk).le) hlam₀0 hlam₁0
    (inv_pos.mpr hW₀).le (inv_pos.mpr hW₁).le
  have hstat := repeaterBDPStationary_vecMul_eq_zero
    (fun k hk ↦ (hlam₀ k hk).le) (fun k hk ↦ (hlam₁ k hk).le) hlam₀0 hlam₁0 hW₀ hW₁
  refine ⟨repeaterBDPStationary K₀ K₁ lam₀ lam₁ W₀ W₁, ⟨hstat, hprob.2⟩,
    fun π ⟨hπ_stat, hπ_sum⟩ ↦ ?_⟩
  by_cases hK : 0 < K₀ + K₁
  · exact (isMarkovGenerator_doubleEndedBDPGenerator K₀ K₁ lam₀ lam₁ W₀⁻¹ W₁⁻¹
      (fun k hk ↦ (hlam₀ k hk).le) (fun k hk ↦ (hlam₁ k hk).le) hlam₀0 hlam₁0
      (inv_pos.mpr hW₀).le (inv_pos.mpr hW₁).le).eq_of_vecMul_eq_zero_of_isIrreducible
      (isIrreducible_offDiagPart_doubleEndedBDPGenerator hK lam₀ lam₁ W₀⁻¹ W₁⁻¹
        hlam₀ hlam₁ hlam₀0 hlam₁0 (inv_pos.mpr hW₀) (inv_pos.mpr hW₁))
      hπ_stat hstat hπ_sum hprob.2
  · have hK0 : K₀ = 0 := by omega
    have hK1 : K₁ = 0 := by omega
    subst hK0 hK1
    have hsub : ∀ s : DoubleEndedBDPState 0 0, s = default := fun s ↦ DoubleEndedBDPState.ext (by
      have hs := s.2; simp only [Nat.cast_zero, neg_zero] at hs
      change s.1 = 0; omega)
    have hv : ∀ f : DoubleEndedBDPState 0 0 → ℝ, (∑ u, f u = 1) → f default = 1 := fun f hf ↦ by
      rw [← hf, Finset.sum_eq_single default (fun t _ hts ↦ (hts (hsub t)).elim) (by simp)]
    ext s; rw [hsub s, hv π hπ_sum, repeaterBDPStationary_def, hv _ hprob.2]

/-- Exact stationary swapping throughput of the fast-reset birth–death model. -/
theorem corollary1_bdp_throughput (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ) :
    q * ((∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ s.1 < 0),
          repeaterBDPStationary K₀ K₁ lam₀ lam₁ W₀ W₁ s * lam₁ 0) +
        (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ 0 < s.1),
          repeaterBDPStationary K₀ K₁ lam₀ lam₁ W₀ W₁ s * lam₀ 0)) =
      bdpThroughput q K₀ K₁ lam₀ lam₁ W₀ W₁ := by
  rw [repeaterBDPStationary_def, doubleEndedBDPMatchRate_eq, bdpThroughput_def,
    bdpE0_def, bdpE1_def, mul_div_assoc]

/-- Any normalized stationary solution `\pi Q_{\mathrm{BDP}} = 0`, `\sum_s \pi_s = 1` under
strictly positive rates yields swapping throughput `bdpThroughput`. -/
theorem corollary1_bdp_throughput_of_stationary (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ : ℝ) (hlam₀ : ∀ k < K₀, 0 < lam₀ k) (hlam₁ : ∀ k < K₁, 0 < lam₁ k)
    (hlam₀0 : 0 ≤ lam₀ 0) (hlam₁0 : 0 ≤ lam₁ 0) (hW₀ : 0 < W₀) (hW₁ : 0 < W₁)
    {π : DoubleEndedBDPState K₀ K₁ → ℝ}
    (hπ : π ᵥ* repeaterBDPGenerator K₀ K₁ lam₀ lam₁ W₀ W₁ = 0)
    (hsum : ∑ s : DoubleEndedBDPState K₀ K₁, π s = 1) :
    q * ((∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ s.1 < 0), π s * lam₁ 0) +
        (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState K₀ K₁ ↦ 0 < s.1), π s * lam₀ 0)) =
      bdpThroughput q K₀ K₁ lam₀ lam₁ W₀ W₁ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_stationary_repeaterBDPGenerator K₀ K₁ lam₀ lam₁ W₀ W₁
    hlam₀ hlam₁ hlam₀0 hlam₁0 hW₀ hW₁
  have hprob := isProbDist_doubleEndedBDPStationary (K₀ := K₀) (K₁ := K₁)
    (fun k hk ↦ (hlam₀ k hk).le) (fun k hk ↦ (hlam₁ k hk).le) hlam₀0 hlam₁0
    (inv_pos.mpr hW₀).le (inv_pos.mpr hW₁).le
  have hstat := repeaterBDPStationary_vecMul_eq_zero
    (fun k hk ↦ (hlam₀ k hk).le) (fun k hk ↦ (hlam₁ k hk).le) hlam₀0 hlam₁0 hW₀ hW₁
  rw [(huniq π ⟨hπ, hsum⟩).trans (huniq _ ⟨hstat, hprob.2⟩).symm]
  exact corollary1_bdp_throughput q K₀ K₁ lam₀ lam₁ W₀ W₁

/-- Rescaled negative-branch mass `(lam₁ 0 / lam₀ 0) * E₀` for the change-of-variables throughput
form (correcting an index swap in the source change of variables). -/
noncomputable def tildeAlpha0 (K₀ : ℕ) (lam₀ : ℕ → ℝ) (lam₁0 W₀ : ℝ) : ℝ :=
  (lam₁0 / lam₀ 0) * bdpE0 K₀ lam₀ lam₁0 W₀

/-- Definitional expansion of `tildeAlpha0`. -/
theorem tildeAlpha0_def (K₀ : ℕ) (lam₀ : ℕ → ℝ) (lam₁0 W₀ : ℝ) :
    tildeAlpha0 K₀ lam₀ lam₁0 W₀ = (lam₁0 / lam₀ 0) * bdpE0 K₀ lam₀ lam₁0 W₀ := rfl

/-- Rescaled positive-branch mass `(lam₀ 0 / lam₁ 0) * E₁` for the change-of-variables throughput
form (correcting an index swap in the source change of variables). -/
noncomputable def tildeAlpha1 (K₁ : ℕ) (lam₁ : ℕ → ℝ) (lam₀0 W₁ : ℝ) : ℝ :=
  (lam₀0 / lam₁ 0) * bdpE1 K₁ lam₁ lam₀0 W₁

/-- Definitional expansion of `tildeAlpha1`. -/
theorem tildeAlpha1_def (K₁ : ℕ) (lam₁ : ℕ → ℝ) (lam₀0 W₁ : ℝ) :
    tildeAlpha1 K₁ lam₁ lam₀0 W₁ = (lam₀0 / lam₁ 0) * bdpE1 K₁ lam₁ lam₀0 W₁ := rfl

/-- Change-of-variables identity for `bdpThroughput` in terms of `tildeAlpha0` and `tildeAlpha1`
whenever both empty-queue arrival rates `lam₀ 0` and `lam₁ 0` are nonzero. -/
theorem bdpThroughput_eq_tildeAlpha (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ) (W₀ W₁ : ℝ)
    (h0 : lam₀ 0 ≠ 0) (h1 : lam₁ 0 ≠ 0) :
    bdpThroughput q K₀ K₁ lam₀ lam₁ W₀ W₁ =
      q * (tildeAlpha0 K₀ lam₀ (lam₁ 0) W₀ * lam₀ 0 +
            tildeAlpha1 K₁ lam₁ (lam₀ 0) W₁ * lam₁ 0) /
        (1 + tildeAlpha0 K₀ lam₀ (lam₁ 0) W₀ * (lam₀ 0 / lam₁ 0) +
          tildeAlpha1 K₁ lam₁ (lam₀ 0) W₁ * (lam₁ 0 / lam₀ 0)) := by
  rw [bdpThroughput_def, tildeAlpha0_def, tildeAlpha1_def]
  have h1' : lam₁ 0 / lam₀ 0 * bdpE0 K₀ lam₀ (lam₁ 0) W₀ * lam₀ 0 =
      lam₁ 0 * bdpE0 K₀ lam₀ (lam₁ 0) W₀ := by field_simp [h0]
  have h2' : lam₀ 0 / lam₁ 0 * bdpE1 K₁ lam₁ (lam₀ 0) W₁ * lam₁ 0 =
      lam₀ 0 * bdpE1 K₁ lam₁ (lam₀ 0) W₁ := by field_simp [h1]
  have h3' : lam₁ 0 / lam₀ 0 * bdpE0 K₀ lam₀ (lam₁ 0) W₀ * (lam₀ 0 / lam₁ 0) =
      bdpE0 K₀ lam₀ (lam₁ 0) W₀ := by field_simp [h0, h1]
  have h4' : lam₀ 0 / lam₁ 0 * bdpE1 K₁ lam₁ (lam₀ 0) W₁ * (lam₁ 0 / lam₀ 0) =
      bdpE1 K₁ lam₁ (lam₀ 0) W₁ := by field_simp [h0, h1]
  rw [h1', h2', h3', h4']

end FastResetBDP

/-! ### 5. Memory-multiplexing arrival rates and six-memory witness -/

section MemoryMultiplexing

/-- State-dependent arrival rate `(K - n) * lamStar` under memory multiplexing. -/
def muxArrivalRate (K : ℕ) (lamStar : ℝ) (n : ℕ) : ℝ :=
  ((K - n : ℕ) : ℝ) * lamStar

/-- Definitional expansion of `muxArrivalRate`. -/
theorem muxArrivalRate_def (K : ℕ) (lamStar : ℝ) (n : ℕ) :
    muxArrivalRate K lamStar n = ((K - n : ℕ) : ℝ) * lamStar := rfl

/-- Evaluation of `muxArrivalRate` at an empty queue. -/
@[simp] theorem muxArrivalRate_zero (K : ℕ) (lamStar : ℝ) :
    muxArrivalRate K lamStar 0 = (K : ℝ) * lamStar := by simp [muxArrivalRate_def]

/-- Under memory multiplexing, the arrival rate vanishes once the queue is full (`n = K`). -/
@[simp] theorem muxArrivalRate_self (K : ℕ) (lamStar : ℝ) :
    muxArrivalRate K lamStar K = 0 := by simp [muxArrivalRate_def]

/-- Under memory multiplexing, the arrival rate is strictly positive for `n < K` and positive
per-memory rate. -/
theorem muxArrivalRate_pos {K n : ℕ} (hn : n < K) {lamStar : ℝ} (hlam : 0 < lamStar) :
    0 < muxArrivalRate K lamStar n :=
  mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)) hlam

/-- Under memory multiplexing with nonnegative per-memory rate, the arrival rate is antitone. -/
theorem muxArrivalRate_antitone (K : ℕ) {lamStar : ℝ} (hlam : 0 ≤ lamStar) :
    Antitone (muxArrivalRate K lamStar) := fun _ _ hab ↦
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hab K)) hlam

/-- Under memory multiplexing with nonnegative per-memory rate, every state-dependent arrival rate
is bounded above by the empty-queue arrival rate `muxArrivalRate K lamStar 0`. -/
theorem muxArrivalRate_le_zero (K k : ℕ) {lamStar : ℝ} (hlam : 0 ≤ lamStar) :
    muxArrivalRate K lamStar k ≤ muxArrivalRate K lamStar 0 :=
  muxArrivalRate_antitone K hlam (Nat.zero_le k)

/-- Non-vacuity witness for a six-memory multiplexed quantum repeater with `(K₀, K₁) = (4, 2)`,
`(λ₀*, λ₁*) = (1, 3)`, `W₀ = W₁ = 1`, `T₀ = T₁ = T_swp = 1/10`, and `q = 1/2`, instantiating
Markov conservation, irreducibility, unique strictly positive steady state, strictly positive
CTMC throughput with flow balance, reversible BDP steady state, stationary BDP throughput
`321 / 191`, and the decreasing-rate property. -/
theorem section6B_multiplexing_witness :
    let lam₀ := muxArrivalRate 4 1
    let lam₁ := muxArrivalRate 2 3
    let Q := repeaterCTMCGenerator 4 2 lam₀ lam₁ 1 1 (1 / 10) (1 / 10) (1 / 10)
    Q.IsMarkovGenerator ∧
    Q.offDiagPart.IsIrreducible ∧
    (∃! π : DoubleEndedQueueState 4 2 → ℝ,
      π ᵥ* Q = 0 ∧ (∑ s : DoubleEndedQueueState 4 2, π s = 1) ∧ (∀ s, 0 < π s) ∧
      0 < ctmcThroughput (1 / 2) 4 2 lam₀ lam₁ π ∧
      ctmcThroughput (1 / 2) 4 2 lam₀ lam₁ π =
        (1 / 2 : ℝ) * ∑ s : DoubleEndedQueueState 4 2, π s * ((s.1.2.1 : ℝ) * (1 / 10 : ℝ)⁻¹)) ∧
    IsReversibleMeasure (repeaterBDPGenerator 4 2 lam₀ lam₁ 1 1)
      (repeaterBDPStationary 4 2 lam₀ lam₁ 1 1) ∧
    ((1 / 2 : ℝ) *
      ((∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState 4 2 ↦ s.1 < 0),
          repeaterBDPStationary 4 2 lam₀ lam₁ 1 1 s * lam₁ 0) +
        (∑ s ∈ Finset.univ.filter (fun s : DoubleEndedBDPState 4 2 ↦ 0 < s.1),
          repeaterBDPStationary 4 2 lam₀ lam₁ 1 1 s * lam₀ 0)) = 321 / 191) ∧
    (∀ k, lam₀ k ≤ lam₀ 0) ∧ (∀ k, lam₁ k ≤ lam₁ 0) := by
  intro lam₀ lam₁ Q
  have hlam₀ : ∀ k < 4, 0 < lam₀ k := fun k hk ↦ muxArrivalRate_pos hk (by norm_num)
  have hlam₁ : ∀ k < 2, 0 < lam₁ k := fun k hk ↦ muxArrivalRate_pos hk (by norm_num)
  obtain ⟨π, ⟨hstat, hsum, hpos, _, _⟩, _⟩ :=
    lemma1_ctmc_steady_state 4 2 lam₀ lam₁ 1 1 (1 / 10) (1 / 10) (1 / 10)
      hlam₀ hlam₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hE0 : bdpE0 4 lam₀ (lam₁ 0) 1 = 88 / 105 := by
    rw [bdpE0_def, doubleEndedBDPNegMass_def]
    simp only [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
      not_false_eq_true]
    simp only [show Finset.Icc 1 1 = {1} by decide, show Finset.Icc 1 2 = {1, 2} by decide,
      show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
      not_false_eq_true]
    norm_num [lam₀, lam₁, muxArrivalRate_def]
  have hE1 : bdpE1 2 lam₁ (lam₀ 0) 1 = 9 / 5 := by
    rw [bdpE1_def, doubleEndedBDPPosMass_def]
    simp only [show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 1 1 = {1} by decide,
      Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true]
    norm_num [lam₀, lam₁, muxArrivalRate_def]
  refine ⟨isMarkovGenerator_repeaterCTMCGenerator 4 2 lam₀ lam₁ 1 1 (1 / 10) (1 / 10) (1 / 10)
      (fun k hk ↦ (hlam₀ k hk).le) (fun k hk ↦ (hlam₁ k hk).le)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isIrreducible_offDiagPart_repeaterCTMCGenerator (by decide) lam₀ lam₁ 1 1
      (1 / 10) (1 / 10) (1 / 10) hlam₀ hlam₁
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ⟨π, ⟨hstat, hsum, hpos,
      ctmcThroughput_pos (by norm_num) (by decide) (by decide) hpos hlam₀ hlam₁,
      (theorem2_ctmc_throughput (1 / 2) 4 2 lam₀ lam₁ 1 1 (1 / 10) (1 / 10) (1 / 10) hstat).2⟩,
      fun π' ⟨hstat', hsum', _⟩ ↦ eq_of_repeater_balance_eq_zero hlam₀ hlam₁
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hstat' hstat hsum' hsum⟩,
    isReversibleMeasure_repeaterBDPStationary (K₀ := 4) (K₁ := 2) (lam₀ := lam₀) (lam₁ := lam₁)
      (W₀ := 1) (W₁ := 1) (hlam₀ 0 (by decide)).le (hlam₁ 0 (by decide)).le
      (by norm_num) (by norm_num),
    by rw [corollary1_bdp_throughput, bdpThroughput_def, hE0, hE1]
       norm_num [lam₀, lam₁, muxArrivalRate_def],
    fun k ↦ muxArrivalRate_le_zero 4 k (by norm_num),
    fun k ↦ muxArrivalRate_le_zero 2 k (by norm_num)⟩

end MemoryMultiplexing

end Papers.arxiv_2608_11429
