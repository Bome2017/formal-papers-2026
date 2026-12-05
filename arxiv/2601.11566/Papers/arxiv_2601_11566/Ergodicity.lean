module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa, Priyank Sinha, "On
   Analyzing the Conditions for Stability of Opportunistic Supply Chains Under Network Growth",
   arXiv:2601.11566 (v1), https://arxiv.org/abs/2601.11566. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11566.Defs
public import PaperLib.Probability.MarkovChain.Unichain
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.MarkovChain.Equilibrium
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.Process.MarkovChain

import Papers.arxiv_2601_11566.ModelFormulation
import TauCeti.Probability.Kernel.Reachability

/-!
# Long-Run Network Behavior: Ergodicity of LOLOG Dynamics (`arXiv:2601.11566`, Section 3.6)

This module formalizes Section 3.6 (`\label{subsec_ergodicity}`, Theorem 6
`\label{thm:ergodicity}`) and the corresponding Appendix B proof
(lines 1370–1421):

1. **Toggle-connectivity**: `IsToggleConnected 𝒢` captures that any two configurations in `𝒢` are
   connected by a finite path of feasible single-edge toggles inside `𝒢`. We prove
   `isToggleConnected_powerset` for any powerset configuration space `E_cand.powerset`.
2. **Theorem 6 (`thm:ergodicity`)**: On a nonempty toggle-connected finite configuration space `𝒢`
   with positive uniform lower bound `η > 0` on feasible single-edge toggle and self-transition
   probabilities, any finite Markov chain `κ : Kernel ↥𝒢 ↥𝒢` (including kernels induced by
   stochastic transition matrices `lologTransitionKernel P hP`) is:
   - irreducible (`isIrreducible_of_isToggleConnected`),
   - aperiodic (`isAperiodic_of_self_pos`),
   - unichain (`isUnichain_of_isToggleConnected`), with a unique invariant probability measure
     `π^*` (`existsUnique_invariant_of_isToggleConnected`),
   - convergent in total variation from every initial probability law `ν`
     (`tendsto_tvDist_ergodicity`),
   - and satisfies almost-sure ergodic Cesàro convergence
     `(1 / T) ∑_{t=1}^T f(G_t) → ∑_{G ∈ 𝒢} f(G) π^*(G)` from any initial law `ν`
     (`ae_tendsto_cesaro_ergodicity`, and `ae_tendsto_cesaro_hasLaw_ergodicity` for any process
     realization `X` with law `markovChainLaw ν κ`).
3. **Connectivity counterexample (`reciprocitySubspace_not_irreducible`,
   `reciprocitySubspace_lolog_not_irreducible`)**: Without `IsToggleConnected`, single-edge
   toggle positivity can hold vacuously on disconnected subspaces such as `{∅, {(0, 1), (1, 0)}}`
   both for `Kernel.id` and for the genuine constrained LOLOG Markov kernel
   `lologConstrainedToggleKernel reciprocityConfigs θ s`, failing irreducibility and uniqueness of
   the stationary distribution.
4. **Canonical LOLOG Markov kernel realizations**: Constructs the explicit lazy LOLOG single-edge
   toggle Markov chain both on any powerset `E_cand.powerset` (`lologToggleMatrix`,
   `lologToggleKernel`, `ae_tendsto_cesaro_lologToggleKernel`) and on any arbitrary feasible
   configuration space `𝒢` (`lologConstrainedToggleMatrix`, `lologConstrainedToggleKernel`,
   `ae_tendsto_cesaro_lologConstrainedToggleKernel`), proving all hypotheses of Theorem 6 hold
   uniformly and instantiating the full ergodic theorem on a 3-agent supply chain.

## Main declarations

- `Papers.arxiv_2601_11566.IsToggleConnected`,
  `Papers.arxiv_2601_11566.isToggleConnected_powerset`.
- `Papers.arxiv_2601_11566.lologTransitionKernel`,
  `Papers.arxiv_2601_11566.isIrreducible_of_isToggleConnected`,
  `Papers.arxiv_2601_11566.isAperiodic_of_self_pos`,
  `Papers.arxiv_2601_11566.existsUnique_invariant_of_isToggleConnected`,
  `Papers.arxiv_2601_11566.tendsto_tvDist_ergodicity`,
  `Papers.arxiv_2601_11566.ae_tendsto_cesaro_ergodicity`,
  `Papers.arxiv_2601_11566.ae_tendsto_cesaro_ergodicity_powerset`.
- `Papers.arxiv_2601_11566.lologToggleMatrix`, `Papers.arxiv_2601_11566.lologToggleKernel`,
  `Papers.arxiv_2601_11566.ae_tendsto_cesaro_lologToggleKernel`,
  `Papers.arxiv_2601_11566.lologConstrainedToggleMatrix`,
  `Papers.arxiv_2601_11566.lologConstrainedToggleKernel`,
  `Papers.arxiv_2601_11566.ae_tendsto_cesaro_lologConstrainedToggleKernel`.
- `Papers.arxiv_2601_11566.reciprocitySubspace_not_irreducible`,
  `Papers.arxiv_2601_11566.reciprocitySubspace_lolog_not_irreducible`,
  `Papers.arxiv_2601_11566.threeAgentLolog_ergodic_witness`.

## Source correspondence

Anchored to `output.tex`:
- Section 3.6 (`\label{subsec_ergodicity}`, lines 762–798) and Appendix B Proof of Theorem 6
  (lines 1370–1421).

## Formalization Notes

- **Theorem 6 (`thm:ergodicity`, lines 777–790 and 1385)**: Statement discrepancy — the theorem
  omits the connectivity hypothesis (`IsToggleConnected 𝒢`) requiring that any two configurations
  in the feasible set `𝒢` be joined by a finite path of single-edge toggles remaining inside `𝒢`;
  see `reciprocitySubspace_not_irreducible` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2601_11566

/-! ### Toggle Connectivity of Feasible Configuration Spaces -/

/-- A finite set of network configurations `𝒢` is *toggle-connected* if any two configurations in
`𝒢` can be joined by a finite sequence of single-edge toggles staying inside `𝒢`. -/
def IsToggleConnected {V : Type*} [DecidableEq V] (𝒢 : Finset (Finset (V × V))) : Prop :=
  ∀ G₁ G₂ : ↥𝒢, Relation.ReflTransGen (fun A B : ↥𝒢 ↦ IsSingleEdgeToggle A.1 B.1) G₁ G₂

/-- Definitional equivalence for `IsToggleConnected`. -/
theorem isToggleConnected_def {V : Type*} [DecidableEq V] (𝒢 : Finset (Finset (V × V))) :
    IsToggleConnected 𝒢 ↔
      ∀ G₁ G₂ : ↥𝒢, Relation.ReflTransGen (fun A B : ↥𝒢 ↦ IsSingleEdgeToggle A.1 B.1) G₁ G₂ := by
  rfl

@[simp, grind =]
theorem isToggleConnected_iff {V : Type*} [DecidableEq V] (𝒢 : Finset (Finset (V × V))) :
    IsToggleConnected 𝒢 ↔
      ∀ G₁ G₂ : ↥𝒢, Relation.ReflTransGen (fun A B : ↥𝒢 ↦ IsSingleEdgeToggle A.1 B.1) G₁ G₂ := by
  rfl

/-- Adding an edge `e ∈ G' \ G` decreases the symmetric-difference cardinality with `G'` by
`1`. -/
private lemma card_symmDiff_insert_lt {V : Type*} [DecidableEq V] {G G' : Finset (V × V)}
    {e : V × V} (heG : e ∉ G) (heG' : e ∈ G') :
    (symmDiff (insert e G) G').card + 1 = (symmDiff G G').card := by
  have hmem : e ∈ symmDiff G G' := Finset.mem_symmDiff.mpr (Or.inr ⟨heG', heG⟩)
  have heq : symmDiff (insert e G) G' = (symmDiff G G').erase e := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
    by_cases hxe : x = e
    · subst hxe; simp [heG, heG']
    · simp [hxe]
  rw [heq, Finset.card_erase_add_one hmem]

/-- Erasing an edge `e ∈ G \ G'` decreases the symmetric-difference cardinality with `G'` by
`1`. -/
private lemma card_symmDiff_erase_lt {V : Type*} [DecidableEq V] {G G' : Finset (V × V)}
    {e : V × V} (heG : e ∈ G) (heG' : e ∉ G') :
    (symmDiff (G.erase e) G').card + 1 = (symmDiff G G').card := by
  have hmem : e ∈ symmDiff G G' := Finset.mem_symmDiff.mpr (Or.inl ⟨heG, heG'⟩)
  have heq : symmDiff (G.erase e) G' = (symmDiff G G').erase e := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_erase]
    by_cases hxe : x = e
    · subst hxe; simp [heG, heG']
    · simp [hxe]
  rw [heq, Finset.card_erase_add_one hmem]

/-- Every full powerset `E_cand.powerset` over a finite pool of feasible links `E_cand` is
toggle-connected. -/
theorem isToggleConnected_powerset {V : Type*} [DecidableEq V] (E_cand : Finset (V × V)) :
    IsToggleConnected E_cand.powerset := by
  rw [isToggleConnected_iff]
  suffices h : ∀ n : ℕ, ∀ G₁ G₂ : ↥(E_cand.powerset),
      (symmDiff G₁.1 G₂.1).card = n →
      Relation.ReflTransGen (fun A B : ↥(E_cand.powerset) ↦ IsSingleEdgeToggle A.1 B.1) G₁ G₂ by
    intro G₁ G₂
    exact h _ G₁ G₂ rfl
  intro n
  induction n with
  | zero =>
    intro G₁ G₂ hcard
    have hsd : symmDiff G₁.1 G₂.1 = ∅ := Finset.card_eq_zero.mp hcard
    have heq : G₁.1 = G₂.1 := by
      ext e
      have := Finset.notMem_empty e
      rw [← hsd, Finset.mem_symmDiff] at this
      tauto
    have : G₁ = G₂ := Subtype.ext heq
    subst this
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro G₁ G₂ hcard
    have hne : (symmDiff G₁.1 G₂.1).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    rw [Finset.mem_symmDiff] at he
    have hG₁sub : G₁.1 ⊆ E_cand := Finset.mem_powerset.mp G₁.2
    have hG₂sub : G₂.1 ⊆ E_cand := Finset.mem_powerset.mp G₂.2
    rcases he with ⟨he₁, he₂⟩ | ⟨he₂, he₁⟩
    · let Gmid : ↥(E_cand.powerset) :=
        ⟨G₁.1.erase e, Finset.mem_powerset.mpr ((Finset.erase_subset e G₁.1).trans hG₁sub)⟩
      have hstep : IsSingleEdgeToggle G₁.1 Gmid.1 := isSingleEdgeToggle_erase he₁
      have hrem : (symmDiff Gmid.1 G₂.1).card = n := by
        dsimp only [Gmid]
        have := card_symmDiff_erase_lt he₁ he₂
        omega
      exact Relation.ReflTransGen.head hstep (ih Gmid G₂ hrem)
    · let Gmid : ↥(E_cand.powerset) :=
        ⟨insert e G₁.1,
          Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hG₂sub he₂, hG₁sub⟩)⟩
      have hstep : IsSingleEdgeToggle G₁.1 Gmid.1 := isSingleEdgeToggle_insert he₁
      have hrem : (symmDiff Gmid.1 G₂.1).card = n := by
        dsimp only [Gmid]
        have := card_symmDiff_insert_lt he₁ he₂
        omega
      exact Relation.ReflTransGen.head hstep (ih Gmid G₂ hrem)

/-! ### Transition Kernels and Theorem 6 (Ergodicity of LOLOG Dynamics) -/

/-- Canonical Markov transition kernel `Kernel ↥𝒢 ↥𝒢` constructed from any row-stochastic
transition matrix `P : Matrix ↥𝒢 ↥𝒢 ℝ`. -/
def lologTransitionKernel {V : Type*} [DecidableEq V] {𝒢 : Finset (Finset (V × V))}
    [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (P : Matrix ↥𝒢 ↥𝒢 ℝ) (hP : IsStochasticMatrix P) : Kernel ↥𝒢 ↥𝒢 :=
  Matrix.rowStochastic.toKernel hP.toRowStochastic

/-- Definitional equation for `lologTransitionKernel`. -/
theorem lologTransitionKernel_def {V : Type*} [DecidableEq V] {𝒢 : Finset (Finset (V × V))}
    [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (P : Matrix ↥𝒢 ↥𝒢 ℝ) (hP : IsStochasticMatrix P) :
    lologTransitionKernel P hP = Matrix.rowStochastic.toKernel hP.toRowStochastic := by
  rfl

/-- `lologTransitionKernel P hP` is a Markov kernel. -/
instance instIsMarkovKernel_lologTransitionKernel {V : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (P : Matrix ↥𝒢 ↥𝒢 ℝ) (hP : IsStochasticMatrix P) :
    IsMarkovKernel (lologTransitionKernel P hP) := by
  rw [lologTransitionKernel_def]
  infer_instance

/-- Singleton transition mass of `lologTransitionKernel P hP` equals `ENNReal.ofReal (P G G')`. -/
@[simp, grind =]
theorem lologTransitionKernel_apply_singleton {V : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (P : Matrix ↥𝒢 ↥𝒢 ℝ) (hP : IsStochasticMatrix P) (G G' : ↥𝒢) :
    lologTransitionKernel P hP G {G'} = ENNReal.ofReal (P G G') := by
  rw [lologTransitionKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply]

/-- Under toggle-connectivity and a uniform positive single-edge toggle lower bound `η > 0`,
the Markov kernel `κ` on `↥𝒢` is irreducible with respect to counting measure. -/
theorem isIrreducible_of_isToggleConnected {V : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} [MeasurableSpace ↥𝒢]
    (κ : Kernel ↥𝒢 ↥𝒢) (hConn : IsToggleConnected 𝒢) {η : ℝ} (hη : 0 < η)
    (hToggle : ∀ G G' : ↥𝒢, IsSingleEdgeToggle G.1 G'.1 → ENNReal.ofReal η ≤ κ G {G'}) :
    Kernel.IsIrreducible Measure.count κ := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro G₁ G₂
  have hpath := (isToggleConnected_iff 𝒢).mp hConn G₁ G₂
  induction hpath with
  | refl => exact Kernel.Reaches.refl G₁
  | @tail B C _ hstep ih =>
    have hpos : 0 < κ B {C} := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hη) (hToggle B C hstep)
    exact ih.trans (Kernel.reaches_of_pos hpos)

/-- Uniformly positive self-transition probability `κ G {G} ≥ η > 0` yields aperiodicity of
`κ`. -/
theorem isAperiodic_of_self_pos {V : Type*} {𝒢 : Finset (Finset (V × V))}
    [MeasurableSpace ↥𝒢] (κ : Kernel ↥𝒢 ↥𝒢) {η : ℝ} (hη : 0 < η)
    (hSelf : ∀ G : ↥𝒢, ENNReal.ofReal η ≤ κ G {G}) :
    κ.IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro G
  exact Kernel.period_eq_one_of_pos_apply
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hη) (hSelf G))

/-- Under `h𝒢 : 𝒢.Nonempty`, `hConn`, and `hToggle`, `κ` is a finite-state unichain kernel. -/
theorem isUnichain_of_isToggleConnected {V : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} [MeasurableSpace ↥𝒢]
    (h𝒢 : 𝒢.Nonempty) (κ : Kernel ↥𝒢 ↥𝒢) (hConn : IsToggleConnected 𝒢) {η : ℝ} (hη : 0 < η)
    (hToggle : ∀ G G' : ↥𝒢, IsSingleEdgeToggle G.1 G'.1 → ENNReal.ofReal η ≤ κ G {G'}) :
    κ.IsUnichain := by
  have : Nonempty ↥𝒢 := ⟨⟨h𝒢.choose, h𝒢.choose_spec⟩⟩
  have : Kernel.IsIrreducible Measure.count κ :=
    isIrreducible_of_isToggleConnected κ hConn hη hToggle
  exact Kernel.isUnichain_of_isIrreducible κ

/-- Under nonemptiness of `𝒢`, toggle-connectivity, and uniform single-edge toggle positivity,
a Markov kernel `κ` admits a unique invariant probability measure on `↥𝒢`. -/
theorem existsUnique_invariant_of_isToggleConnected {V : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (h𝒢 : 𝒢.Nonempty) (κ : Kernel ↥𝒢 ↥𝒢) [IsMarkovKernel κ]
    (hConn : IsToggleConnected 𝒢) {η : ℝ} (hη : 0 < η)
    (hToggle : ∀ G G' : ↥𝒢, IsSingleEdgeToggle G.1 G'.1 → ENNReal.ofReal η ≤ κ G {G'}) :
    ∃! π : Measure ↥𝒢, IsProbabilityMeasure π ∧ κ.Invariant π := by
  have hUni := isUnichain_of_isToggleConnected h𝒢 κ hConn hη hToggle
  exact (Kernel.isUnichain_iff_existsUnique_invariant_probabilityMeasure κ).mp hUni

/-- Under nonemptiness of `𝒢`, toggle-connectivity, and uniform positive lower bounds on
single-edge toggles and self-transitions, for every initial probability law `ν` the `n`-step
marginal law `(κ ^ n) ∘ₘ ν` converges in total variation to the unique stationary distribution. -/
theorem tendsto_tvDist_ergodicity {V : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (h𝒢 : 𝒢.Nonempty) (κ : Kernel ↥𝒢 ↥𝒢) [IsMarkovKernel κ]
    (hConn : IsToggleConnected 𝒢) {η : ℝ} (hη : 0 < η)
    (hToggle : ∀ G G' : ↥𝒢, IsSingleEdgeToggle G.1 G'.1 → ENNReal.ofReal η ≤ κ G {G'})
    (hSelf : ∀ G : ↥𝒢, ENNReal.ofReal η ≤ κ G {G})
    (ν : Measure ↥𝒢) [IsProbabilityMeasure ν] :
    ∃ π_star : Measure ↥𝒢, IsProbabilityMeasure π_star ∧ κ.Invariant π_star ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π_star) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel ↥𝒢 ↥𝒢) ∘ₘ ν) π_star) atTop (𝓝 0) := by
  have hUni := isUnichain_of_isToggleConnected h𝒢 κ hConn hη hToggle
  have hAp := isAperiodic_of_self_pos κ hη hSelf
  have : IsProbabilityMeasure hUni.stationary := hUni.isProbabilityMeasure_stationary
  refine ⟨hUni.stationary, hUni.isProbabilityMeasure_stationary, hUni.invariant_stationary,
    fun π' hπ'_prob hπ'_inv ↦ hUni.eq_stationary hπ'_inv, ?_⟩
  exact hUni.tendsto_tvDist_pow_comp_of_isAperiodic hAp ν

/-- Helper decomposing `∑ t ∈ Finset.Icc 1 T, f (ω t)` by singleton visit counts over finite
`↥𝒢`. -/
private lemma sum_Icc_eq_sum_visitCount {α : Type*} [Fintype α]
    (f : α → ℝ) (ω : ℕ → α) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, f (ω t) =
      ∑ a : α, f a * (visitCount (fun k ↦ ω (k + 1)) a T : ℝ) := by
  classical
  have hshift :
      ∑ t ∈ Finset.Icc 1 T, f (ω t) = ∑ k ∈ Finset.range T, f (ω (k + 1)) := by
    have hmap : Finset.Icc 1 T = (Finset.range T).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, hT⟩
        exact ⟨t - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hmap, Finset.sum_map]
    rfl
  rw [hshift]
  have hdecomp (k : ℕ) :
      f (ω (k + 1)) = ∑ a : α, if ω (k + 1) = a then f a else 0 := by
    simp
  simp_rw [hdecomp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hvc : (visitCount (fun k ↦ ω (k + 1)) a T : ℝ) =
      ∑ k ∈ Finset.range T, if ω (k + 1) = a then (1 : ℝ) else 0 := by
    rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]
    simp
  rw [hvc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Ergodicity of finite toggle-connected Markov dynamics: under nonemptiness of `𝒢`,
toggle-connectivity, and uniform positive lower bounds `η > 0` on single-edge toggles and
self-transitions, for every initial probability law `ν` and every observable `f : ↥𝒢 → ℝ`, the
Cesàro time average `(1 / T) ∑_{t=1}^T f(ω t)` converges almost surely to its expectation
`∑_{G ∈ 𝒢} f(G) π^*(G)` under the unique stationary distribution `π^*`. -/
theorem ae_tendsto_cesaro_ergodicity {V : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (h𝒢 : 𝒢.Nonempty) (κ : Kernel ↥𝒢 ↥𝒢) [IsMarkovKernel κ]
    (hConn : IsToggleConnected 𝒢) {η : ℝ} (hη : 0 < η)
    (hToggle : ∀ G G' : ↥𝒢, IsSingleEdgeToggle G.1 G'.1 → ENNReal.ofReal η ≤ κ G {G'})
    (hSelf : ∀ G : ↥𝒢, ENNReal.ofReal η ≤ κ G {G})
    (ν : Measure ↥𝒢) [IsProbabilityMeasure ν] (f : ↥𝒢 → ℝ) :
    ∃ π_star : Measure ↥𝒢, IsProbabilityMeasure π_star ∧ κ.Invariant π_star ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π_star) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel ↥𝒢 ↥𝒢) ∘ₘ ν) π_star) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂markovChainLaw ν κ,
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, f (ω t)) atTop
          (𝓝 (∑ G : ↥𝒢, f G * π_star.real {G})) := by
  have hUni := isUnichain_of_isToggleConnected h𝒢 κ hConn hη hToggle
  have hAp := isAperiodic_of_self_pos κ hη hSelf
  have : IsProbabilityMeasure hUni.stationary := hUni.isProbabilityMeasure_stationary
  refine ⟨hUni.stationary, hUni.isProbabilityMeasure_stationary, hUni.invariant_stationary,
    fun π' hπ'_prob hπ'_inv ↦ hUni.eq_stationary hπ'_inv,
    hUni.tendsto_tvDist_pow_comp_of_isAperiodic hAp ν, ?_⟩
  have hall :
      ∀ᵐ ω ∂markovChainLaw ν κ,
        ∀ G : ↥𝒢, Tendsto (fun T : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) G T : ℝ) / T) atTop
          (𝓝 (hUni.stationary.real {G})) :=
    ae_all_iff.mpr fun G ↦ hUni.ae_tendsto_visitCount_div_markovChainLaw ν G
  filter_upwards [hall] with ω hω
  have hrewrite :
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, f (ω t)) =
        fun T : ℕ ↦ ∑ G : ↥𝒢, f G * ((visitCount (fun k ↦ ω (k + 1)) G T : ℝ) / T) := by
    ext T
    rw [sum_Icc_eq_sum_visitCount, Finset.mul_sum]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    ring
  rw [hrewrite]
  exact tendsto_finsetSum Finset.univ fun G _ ↦ tendsto_const_nhds.mul (hω G)

/-- Realization form of `ae_tendsto_cesaro_ergodicity` for any process `X : ℕ → Ω → ↥𝒢` with path
law `markovChainLaw ν κ` on an arbitrary sample space `Ω`. -/
theorem ae_tendsto_cesaro_hasLaw_ergodicity {V Ω : Type*} [DecidableEq V]
    {𝒢 : Finset (Finset (V × V))} [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ↥𝒢}
    (h𝒢 : 𝒢.Nonempty) (κ : Kernel ↥𝒢 ↥𝒢) [IsMarkovKernel κ]
    (hConn : IsToggleConnected 𝒢) {η : ℝ} (hη : 0 < η)
    (hToggle : ∀ G G' : ↥𝒢, IsSingleEdgeToggle G.1 G'.1 → ENNReal.ofReal η ≤ κ G {G'})
    (hSelf : ∀ G : ↥𝒢, ENNReal.ofReal η ≤ κ G {G})
    (ν : Measure ↥𝒢) [IsProbabilityMeasure ν]
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) P) (f : ↥𝒢 → ℝ) :
    ∃ π_star : Measure ↥𝒢, IsProbabilityMeasure π_star ∧ κ.Invariant π_star ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π_star) ∧
      Tendsto (fun n : ℕ ↦ tvDist (P.map (X n)) π_star) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P,
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, f (X t ω)) atTop
          (𝓝 (∑ G : ↥𝒢, f G * π_star.real {G})) := by
  obtain ⟨π_star, hπ_prob, hπ_inv, hπ_uniq, htv, hae⟩ :=
    ae_tendsto_cesaro_ergodicity h𝒢 κ hConn hη hToggle hSelf ν f
  have hMap : ∀ n : ℕ, P.map (X n) = (κ ^ n : Kernel ↥𝒢 ↥𝒢) ∘ₘ ν := fun n ↦ by
    simpa only [Measure.markovChainLaw_map_eval] using (hX.eval_markovChainLaw ν κ n).map_eq
  refine ⟨π_star, hπ_prob, hπ_inv, hπ_uniq, ?_, ?_⟩
  · simpa only [hMap] using htv
  · rw [← hX.map_eq] at hae
    exact ae_of_ae_map hX.aemeasurable hae

/-- Specialization of `ae_tendsto_cesaro_ergodicity` to the full powerset `E_cand.powerset` of any
candidate edge pool `E_cand`, discharging `IsToggleConnected` automatically. -/
theorem ae_tendsto_cesaro_ergodicity_powerset {V : Type*} [DecidableEq V]
    (E_cand : Finset (V × V))
    [MeasurableSpace ↥(E_cand.powerset)] [MeasurableSingletonClass ↥(E_cand.powerset)]
    (κ : Kernel ↥(E_cand.powerset) ↥(E_cand.powerset)) [IsMarkovKernel κ]
    {η : ℝ} (hη : 0 < η)
    (hToggle : ∀ G G' : ↥(E_cand.powerset),
      IsSingleEdgeToggle G.1 G'.1 → ENNReal.ofReal η ≤ κ G {G'})
    (hSelf : ∀ G : ↥(E_cand.powerset), ENNReal.ofReal η ≤ κ G {G})
    (ν : Measure ↥(E_cand.powerset)) [IsProbabilityMeasure ν]
    (f : ↥(E_cand.powerset) → ℝ) :
    ∃ π_star : Measure ↥(E_cand.powerset), IsProbabilityMeasure π_star ∧ κ.Invariant π_star ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π_star) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel ↥(E_cand.powerset) ↥(E_cand.powerset)) ∘ₘ ν)
        π_star) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂markovChainLaw ν κ,
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, f (ω t)) atTop
          (𝓝 (∑ G : ↥(E_cand.powerset), f G * π_star.real {G})) :=
  ae_tendsto_cesaro_ergodicity ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    κ (isToggleConnected_powerset E_cand) hη hToggle hSelf ν f

/-! ### Concrete LOLOG Single-Edge Toggle Markov Chain and Connectivity Counterexample -/

/-- Lazy LOLOG single-edge toggle transition matrix on `E_cand.powerset`: from configuration `G`,
a single-edge toggle to `G' ≠ G` happens with probability
`(2 * |E_cand|)⁻¹ * lologConfigProb {G, G'} θ s G'`, and the remaining mass `≥ 1 / 2` stays at
`G`. -/
def lologToggleMatrix {V : Type*} [DecidableEq V] {d : ℕ} (E_cand : Finset (V × V))
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    Matrix ↥(E_cand.powerset) ↥(E_cand.powerset) ℝ :=
  Matrix.of fun G G' ↦
    if G' = G then
      1 - ∑ H : ↥(E_cand.powerset),
        if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
          (2 * (E_cand.card : ℝ))⁻¹ *
            lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
        else 0
    else if (symmDiff G.1 G'.1).card = 1 then
      (2 * (E_cand.card : ℝ))⁻¹ *
        lologConfigProb ({G.1, G'.1} : Finset (Finset (V × V))) θ s G'.1
    else 0

/-- Off-diagonal entry of `lologToggleMatrix` at a single-edge neighbor `H`. -/
theorem lologToggleMatrix_apply_of_toggle {V : Type*} [DecidableEq V] {d : ℕ}
    (E_cand : Finset (V × V)) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ)
    {G G' : ↥(E_cand.powerset)} (htog : IsSingleEdgeToggle G.1 G'.1) :
    lologToggleMatrix E_cand θ s G G' =
      (2 * (E_cand.card : ℝ))⁻¹ *
        lologConfigProb ({G.1, G'.1} : Finset (Finset (V × V))) θ s G'.1 := by
  have hne : G' ≠ G := fun h ↦ htog.ne (congrArg Subtype.val h).symm
  have hcard : (symmDiff G.1 G'.1).card = 1 := (isSingleEdgeToggle_iff _ _).mp htog
  simp only [lologToggleMatrix, Matrix.of_apply, hne, ↓reduceIte, hcard]

/-- Count of single-edge neighbors of `G` in `E_cand.powerset` is at most `E_cand.card`. -/
private lemma card_toggleNeighbors_le {V : Type*} [DecidableEq V] (E_cand : Finset (V × V))
    (G : ↥(E_cand.powerset)) :
    (Finset.univ.filter (fun H : ↥(E_cand.powerset) ↦
      H ≠ G ∧ (symmDiff G.1 H.1).card = 1)).card ≤ E_cand.card := by
  let ψ (e : V × V) : ↥(E_cand.powerset) :=
    if h : symmDiff G.1 {e} ∈ E_cand.powerset then ⟨symmDiff G.1 {e}, h⟩ else G
  have hsub :
      Finset.univ.filter (fun H : ↥(E_cand.powerset) ↦ H ≠ G ∧ (symmDiff G.1 H.1).card = 1) ⊆
        E_cand.image ψ := by
    intro H hH
    rw [Finset.mem_filter] at hH
    obtain ⟨_, _, hcard⟩ := hH
    rw [Finset.card_eq_one] at hcard
    obtain ⟨e, he⟩ := hcard
    have he_sd : e ∈ symmDiff G.1 H.1 := by rw [he]; exact Finset.mem_singleton_self e
    have he_cand : e ∈ E_cand := by
      have hG : G.1 ⊆ E_cand := Finset.mem_powerset.mp G.2
      have hH_sub : H.1 ⊆ E_cand := Finset.mem_powerset.mp H.2
      rw [Finset.mem_symmDiff] at he_sd
      rcases he_sd with ⟨heG, _⟩ | ⟨heH, _⟩
      · exact hG heG
      · exact hH_sub heH
    have hH_eq : symmDiff G.1 {e} = H.1 := by
      rw [← he]
      ext x
      simp only [Finset.mem_symmDiff]
      tauto
    have hmem_pow : symmDiff G.1 {e} ∈ E_cand.powerset := by
      rw [hH_eq]
      exact H.2
    rw [Finset.mem_image]
    refine ⟨e, he_cand, ?_⟩
    simp only [ψ, hmem_pow, ↓reduceDIte]
    exact Subtype.ext hH_eq
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma lologToggleMatrix_offdiag_sum_le {V : Type*} [DecidableEq V] {d : ℕ}
    (E_cand : Finset (V × V)) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ)
    (G : ↥(E_cand.powerset)) :
    (∑ H : ↥(E_cand.powerset),
      if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
        (2 * (E_cand.card : ℝ))⁻¹ *
          lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
      else 0) ≤ (1 / 2 : ℝ) := by
  have h_term_le : ∀ H : ↥(E_cand.powerset),
      (if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
        (2 * (E_cand.card : ℝ))⁻¹ *
          lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
      else 0) ≤
        if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then (2 * (E_cand.card : ℝ))⁻¹ else 0 := by
    intro H
    split_ifs
    · have hprob_le : lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1 ≤ 1 :=
        lologConfigProb_le_one (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) θ s
      calc (2 * (E_cand.card : ℝ))⁻¹ *
            lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
          ≤ (2 * (E_cand.card : ℝ))⁻¹ * 1 := mul_le_mul_of_nonneg_left hprob_le (by positivity)
        _ = (2 * (E_cand.card : ℝ))⁻¹ := mul_one _
    · exact le_rfl
  calc ∑ H : ↥(E_cand.powerset),
        (if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
          (2 * (E_cand.card : ℝ))⁻¹ *
            lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
        else 0)
      ≤ ∑ H : ↥(E_cand.powerset),
          if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then (2 * (E_cand.card : ℝ))⁻¹ else 0 :=
        Finset.sum_le_sum fun H _ ↦ h_term_le H
    _ = ((Finset.univ.filter (fun H : ↥(E_cand.powerset) ↦
          H ≠ G ∧ (symmDiff G.1 H.1).card = 1)).card : ℝ) * (2 * (E_cand.card : ℝ))⁻¹ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (E_cand.card : ℝ) * (2 * (E_cand.card : ℝ))⁻¹ := by
        gcongr
        exact_mod_cast card_toggleNeighbors_le E_cand G
    _ ≤ 1 / 2 := by
        by_cases h0 : E_cand.card = 0
        · simp [h0]
        · have hpos : (0 : ℝ) < (E_cand.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          have hEq : (E_cand.card : ℝ) * (2 * (E_cand.card : ℝ))⁻¹ = 1 / 2 := by
            field_simp [hpos.ne']
          rw [hEq]

/-- `lologToggleMatrix E_cand θ s` is a row-stochastic transition matrix over
`↥(E_cand.powerset)`. -/
theorem isStochasticMatrix_lologToggleMatrix {V : Type*} [DecidableEq V] {d : ℕ}
    (E_cand : Finset (V × V)) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    IsStochasticMatrix (lologToggleMatrix E_cand θ s) := by
  have h_off_nonneg : ∀ G H : ↥(E_cand.powerset), H ≠ G →
      0 ≤ lologToggleMatrix E_cand θ s G H := by
    intro G H hne
    simp only [lologToggleMatrix, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs with htog
    · refine mul_nonneg (by positivity) ?_
      exact (lologConfigProb_pos ⟨G.1, Finset.mem_insert_self _ _⟩ θ s H.1).le
    · exact le_rfl
  refine ⟨fun G G' ↦ ?_, fun G ↦ ?_⟩
  · by_cases hEq : G' = G
    · rw [hEq]
      have hsub := lologToggleMatrix_offdiag_sum_le E_cand θ s G
      have hdiag :
          lologToggleMatrix E_cand θ s G G =
            1 - ∑ H : ↥(E_cand.powerset),
              if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
                (2 * (E_cand.card : ℝ))⁻¹ *
                  lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
              else 0 := by
        simp [lologToggleMatrix]
      rw [hdiag]
      linarith
    · exact h_off_nonneg G G' hEq
  · have hsplit :
        ∑ G' : ↥(E_cand.powerset), lologToggleMatrix E_cand θ s G G' =
          lologToggleMatrix E_cand θ s G G +
            ∑ H ∈ Finset.univ.erase G, lologToggleMatrix E_cand θ s G H := by
      rw [← Finset.add_sum_erase Finset.univ (fun G' ↦ lologToggleMatrix E_cand θ s G G')
        (Finset.mem_univ G)]
    rw [hsplit]
    have hdiag :
        lologToggleMatrix E_cand θ s G G =
          1 - ∑ H ∈ Finset.univ.erase G, lologToggleMatrix E_cand θ s G H := by
      have hdiag0 :
          lologToggleMatrix E_cand θ s G G =
            1 - ∑ H : ↥(E_cand.powerset),
              if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
                (2 * (E_cand.card : ℝ))⁻¹ *
                  lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
              else 0 := by
        simp [lologToggleMatrix]
      rw [hdiag0]
      congr 1
      rw [← Finset.sum_filter]
      have hfil :
          Finset.univ.filter (fun H : ↥(E_cand.powerset) ↦ H ≠ G) = Finset.univ.erase G := by
        ext H; simp [and_comm]
      have hsum_eq :
          ∑ H ∈ Finset.univ.erase G, lologToggleMatrix E_cand θ s G H =
            ∑ H ∈ Finset.univ.filter (fun H : ↥(E_cand.powerset) ↦
              H ≠ G ∧ (symmDiff G.1 H.1).card = 1),
              (2 * (E_cand.card : ℝ))⁻¹ *
                lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1 := by
        rw [← hfil]
        have h1 :
            ∑ H ∈ Finset.univ.filter (fun H : ↥(E_cand.powerset) ↦ H ≠ G),
              lologToggleMatrix E_cand θ s G H =
              ∑ H ∈ Finset.univ.filter (fun H : ↥(E_cand.powerset) ↦ H ≠ G),
                if (symmDiff G.1 H.1).card = 1 then
                  (2 * (E_cand.card : ℝ))⁻¹ *
                    lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
                else 0 := by
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          have hne : H ≠ G := (Finset.mem_filter.mp hH).2
          simp [lologToggleMatrix, hne]
        rw [h1, ← Finset.sum_filter]
        congr 1
        ext H
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsum_eq]
    linarith

/-- Self-transition probability in `lologToggleMatrix` is at least `1 / 2`. -/
theorem one_half_le_lologToggleMatrix_self {V : Type*} [DecidableEq V] {d : ℕ}
    (E_cand : Finset (V × V)) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ)
    (G : ↥(E_cand.powerset)) : (1 / 2 : ℝ) ≤ lologToggleMatrix E_cand θ s G G := by
  have hsub := lologToggleMatrix_offdiag_sum_le E_cand θ s G
  have hdiag :
      lologToggleMatrix E_cand θ s G G =
        1 - ∑ H : ↥(E_cand.powerset),
          if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
            (2 * (E_cand.card : ℝ))⁻¹ *
              lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
          else 0 := by
    simp [lologToggleMatrix]
  rw [hdiag]
  linarith

/-- The lazy LOLOG single-edge toggle Markov kernel over `↥(E_cand.powerset)`. -/
def lologToggleKernel {V : Type*} [DecidableEq V] {d : ℕ} (E_cand : Finset (V × V))
    [MeasurableSpace ↥(E_cand.powerset)] [MeasurableSingletonClass ↥(E_cand.powerset)]
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    Kernel ↥(E_cand.powerset) ↥(E_cand.powerset) :=
  lologTransitionKernel (lologToggleMatrix E_cand θ s)
    (isStochasticMatrix_lologToggleMatrix E_cand θ s)

/-- Definitional equation for `lologToggleKernel`. -/
theorem lologToggleKernel_def {V : Type*} [DecidableEq V] {d : ℕ} (E_cand : Finset (V × V))
    [MeasurableSpace ↥(E_cand.powerset)] [MeasurableSingletonClass ↥(E_cand.powerset)]
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    lologToggleKernel E_cand θ s =
      lologTransitionKernel (lologToggleMatrix E_cand θ s)
        (isStochasticMatrix_lologToggleMatrix E_cand θ s) := by
  rfl

/-- `lologToggleKernel E_cand θ s` is a Markov kernel. -/
instance instIsMarkovKernel_lologToggleKernel {V : Type*} [DecidableEq V] {d : ℕ}
    (E_cand : Finset (V × V)) [MeasurableSpace ↥(E_cand.powerset)]
    [MeasurableSingletonClass ↥(E_cand.powerset)]
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    IsMarkovKernel (lologToggleKernel E_cand θ s) := by
  rw [lologToggleKernel_def]
  exact instIsMarkovKernel_lologTransitionKernel _ _

/-- For any finite candidate edge set `E_cand`, sensitivity vector `θ : Fin d → ℝ`, and
statistic vector `s`, the lazy LOLOG Markov kernel `lologToggleKernel E_cand θ s` admits a
unique stationary distribution `π_star` and satisfies total-variation and almost-sure Cesàro
convergence from every initial probability law `ν`. -/
theorem ae_tendsto_cesaro_lologToggleKernel {V : Type*} [DecidableEq V] {d : ℕ}
    (E_cand : Finset (V × V))
    [MeasurableSpace ↥(E_cand.powerset)] [MeasurableSingletonClass ↥(E_cand.powerset)]
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ)
    (ν : Measure ↥(E_cand.powerset)) [IsProbabilityMeasure ν]
    (f : ↥(E_cand.powerset) → ℝ) :
    ∃ π_star : Measure ↥(E_cand.powerset),
      IsProbabilityMeasure π_star ∧
      (lologToggleKernel E_cand θ s).Invariant π_star ∧
      (∀ π', IsProbabilityMeasure π' →
        (lologToggleKernel E_cand θ s).Invariant π' → π' = π_star) ∧
      Tendsto (fun n : ℕ ↦
        tvDist (((lologToggleKernel E_cand θ s) ^ n :
          Kernel ↥(E_cand.powerset) ↥(E_cand.powerset)) ∘ₘ ν) π_star) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂markovChainLaw ν (lologToggleKernel E_cand θ s),
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, f (ω t)) atTop
          (𝓝 (∑ G : ↥(E_cand.powerset), f G * π_star.real {G})) := by
  let G₀ : ↥(E_cand.powerset) := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  by_cases hE : E_cand.card = 0
  · refine ae_tendsto_cesaro_ergodicity_powerset E_cand (lologToggleKernel E_cand θ s)
      (η := 1 / 2) (by norm_num) ?_ ?_ ν f
    · intro G G' htog
      exfalso
      have hE₀ : E_cand = ∅ := Finset.card_eq_zero.mp hE
      have hG : G.1 = ∅ := by
        have hsub : G.1 ⊆ E_cand := Finset.mem_powerset.mp G.2
        exact Finset.subset_empty.mp (hE₀ ▸ hsub)
      have hG' : G'.1 = ∅ := by
        have hsub : G'.1 ⊆ E_cand := Finset.mem_powerset.mp G'.2
        exact Finset.subset_empty.mp (hE₀ ▸ hsub)
      rw [hG, hG'] at htog
      exact htog.ne rfl
    · intro G
      rw [lologToggleKernel_def, lologTransitionKernel_apply_singleton]
      exact ENNReal.ofReal_le_ofReal (one_half_le_lologToggleMatrix_self E_cand θ s G)
  · have hEpos : (0 : ℝ) < (E_cand.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE)
    let p_fn : ↥(E_cand.powerset) × ↥(E_cand.powerset) → ℝ :=
      fun p ↦ (2 * (E_cand.card : ℝ))⁻¹ *
        lologConfigProb ({p.1.1, p.2.1} : Finset (Finset (V × V))) θ s p.2.1
    let hne_univ : (Finset.univ : Finset (↥(E_cand.powerset) × ↥(E_cand.powerset))).Nonempty :=
      ⟨(G₀, G₀), Finset.mem_univ _⟩
    let m_pair : ℝ := Finset.univ.inf' hne_univ p_fn
    have hm_pos : 0 < m_pair := by
      rw [Finset.lt_inf'_iff]
      intro p _
      exact mul_pos (by positivity)
        (lologConfigProb_pos ⟨p.1.1, Finset.mem_insert_self _ _⟩ θ s p.2.1)
    let η : ℝ := min (1 / 2 : ℝ) m_pair
    have hη_pos : 0 < η := lt_min (by norm_num) hm_pos
    refine ae_tendsto_cesaro_ergodicity_powerset E_cand (lologToggleKernel E_cand θ s)
      (η := η) hη_pos ?_ ?_ ν f
    · intro G G' htog
      rw [lologToggleKernel_def, lologTransitionKernel_apply_singleton,
        lologToggleMatrix_apply_of_toggle E_cand θ s htog]
      exact ENNReal.ofReal_le_ofReal
        ((min_le_right _ _).trans (Finset.inf'_le p_fn (Finset.mem_univ (G, G'))))
    · intro G
      rw [lologToggleKernel_def, lologTransitionKernel_apply_singleton]
      exact ENNReal.ofReal_le_ofReal
        ((min_le_left _ _).trans (one_half_le_lologToggleMatrix_self E_cand θ s G))

/-! ### Constrained LOLOG Single-Edge Toggle Markov Chain -/

/-- Constrained lazy LOLOG single-edge toggle transition matrix on an arbitrary finite
configuration space `𝒢 : Finset (Finset (V × V))`: from `G ∈ 𝒢`, any single-edge neighbor
`G' ∈ 𝒢` (`G' ≠ G`) is visited with probability `(2 * |𝒢|)⁻¹ * lologConfigProb {G, G'} θ s G'`,
leaving self-transition probability at least `1 / 2`. -/
def lologConstrainedToggleMatrix {V : Type*} [DecidableEq V] {d : ℕ}
    (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    Matrix ↥𝒢 ↥𝒢 ℝ :=
  Matrix.of fun G G' ↦
    if G' = G then
      1 - ∑ H : ↥𝒢,
        if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
          (2 * (𝒢.card : ℝ))⁻¹ *
            lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
        else 0
    else if (symmDiff G.1 G'.1).card = 1 then
      (2 * (𝒢.card : ℝ))⁻¹ *
        lologConfigProb ({G.1, G'.1} : Finset (Finset (V × V))) θ s G'.1
    else 0

/-- Off-diagonal entry of `lologConstrainedToggleMatrix` at a single-edge neighbor `G' ∈ 𝒢`. -/
theorem lologConstrainedToggleMatrix_apply_of_toggle {V : Type*} [DecidableEq V] {d : ℕ}
    (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ)
    {G G' : ↥𝒢} (htog : IsSingleEdgeToggle G.1 G'.1) :
    lologConstrainedToggleMatrix 𝒢 θ s G G' =
      (2 * (𝒢.card : ℝ))⁻¹ *
        lologConfigProb ({G.1, G'.1} : Finset (Finset (V × V))) θ s G'.1 := by
  have hne : G' ≠ G := fun h ↦ htog.ne (congrArg Subtype.val h).symm
  have hcard : (symmDiff G.1 G'.1).card = 1 := (isSingleEdgeToggle_iff _ _).mp htog
  simp only [lologConstrainedToggleMatrix, Matrix.of_apply, hne, ↓reduceIte, hcard]

private lemma lologConstrainedToggleMatrix_offdiag_sum_le {V : Type*} [DecidableEq V] {d : ℕ}
    (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ)
    (G : ↥𝒢) :
    (∑ H : ↥𝒢,
      if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
        (2 * (𝒢.card : ℝ))⁻¹ *
          lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
      else 0) ≤ (1 / 2 : ℝ) := by
  have h_term_le : ∀ H : ↥𝒢,
      (if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
        (2 * (𝒢.card : ℝ))⁻¹ *
          lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
      else 0) ≤
        if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then (2 * (𝒢.card : ℝ))⁻¹ else 0 := by
    intro H
    split_ifs
    · have hprob_le : lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1 ≤ 1 :=
        lologConfigProb_le_one (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) θ s
      calc (2 * (𝒢.card : ℝ))⁻¹ *
            lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
          ≤ (2 * (𝒢.card : ℝ))⁻¹ * 1 := mul_le_mul_of_nonneg_left hprob_le (by positivity)
        _ = (2 * (𝒢.card : ℝ))⁻¹ := mul_one _
    · exact le_rfl
  calc ∑ H : ↥𝒢,
        (if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
          (2 * (𝒢.card : ℝ))⁻¹ *
            lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
        else 0)
      ≤ ∑ H : ↥𝒢,
          if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then (2 * (𝒢.card : ℝ))⁻¹ else 0 :=
        Finset.sum_le_sum fun H _ ↦ h_term_le H
    _ = ((Finset.univ.filter (fun H : ↥𝒢 ↦
          H ≠ G ∧ (symmDiff G.1 H.1).card = 1)).card : ℝ) * (2 * (𝒢.card : ℝ))⁻¹ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (𝒢.card : ℝ) * (2 * (𝒢.card : ℝ))⁻¹ := by
        gcongr
        have hle : (Finset.univ.filter (fun H : ↥𝒢 ↦
            H ≠ G ∧ (symmDiff G.1 H.1).card = 1)).card ≤ (Finset.univ : Finset ↥𝒢).card :=
          Finset.card_filter_le _ _
        rw [Finset.card_univ, Fintype.card_coe] at hle
        exact_mod_cast hle
    _ ≤ 1 / 2 := by
        have hpos : (0 : ℝ) < (𝒢.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨G.1, G.2⟩)
        have hEq : (𝒢.card : ℝ) * (2 * (𝒢.card : ℝ))⁻¹ = 1 / 2 := by
          field_simp [hpos.ne']
        rw [hEq]

/-- `lologConstrainedToggleMatrix 𝒢 θ s` is a row-stochastic transition matrix over `↥𝒢`. -/
theorem isStochasticMatrix_lologConstrainedToggleMatrix {V : Type*} [DecidableEq V] {d : ℕ}
    (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    IsStochasticMatrix (lologConstrainedToggleMatrix 𝒢 θ s) := by
  have h_off_nonneg : ∀ G H : ↥𝒢, H ≠ G →
      0 ≤ lologConstrainedToggleMatrix 𝒢 θ s G H := by
    intro G H hne
    simp only [lologConstrainedToggleMatrix, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs with htog
    · refine mul_nonneg (by positivity) ?_
      exact (lologConfigProb_pos ⟨G.1, Finset.mem_insert_self _ _⟩ θ s H.1).le
    · exact le_rfl
  refine ⟨fun G G' ↦ ?_, fun G ↦ ?_⟩
  · by_cases hEq : G' = G
    · rw [hEq]
      have hsub := lologConstrainedToggleMatrix_offdiag_sum_le 𝒢 θ s G
      have hdiag :
          lologConstrainedToggleMatrix 𝒢 θ s G G =
            1 - ∑ H : ↥𝒢,
              if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
                (2 * (𝒢.card : ℝ))⁻¹ *
                  lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
              else 0 := by
        simp [lologConstrainedToggleMatrix]
      rw [hdiag]
      linarith
    · exact h_off_nonneg G G' hEq
  · have hsplit :
        ∑ G' : ↥𝒢, lologConstrainedToggleMatrix 𝒢 θ s G G' =
          lologConstrainedToggleMatrix 𝒢 θ s G G +
            ∑ H ∈ Finset.univ.erase G, lologConstrainedToggleMatrix 𝒢 θ s G H := by
      rw [← Finset.add_sum_erase Finset.univ (fun G' ↦ lologConstrainedToggleMatrix 𝒢 θ s G G')
        (Finset.mem_univ G)]
    rw [hsplit]
    have hdiag :
        lologConstrainedToggleMatrix 𝒢 θ s G G =
          1 - ∑ H ∈ Finset.univ.erase G, lologConstrainedToggleMatrix 𝒢 θ s G H := by
      have hdiag0 :
          lologConstrainedToggleMatrix 𝒢 θ s G G =
            1 - ∑ H : ↥𝒢,
              if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
                (2 * (𝒢.card : ℝ))⁻¹ *
                  lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
              else 0 := by
        simp [lologConstrainedToggleMatrix]
      rw [hdiag0]
      congr 1
      rw [← Finset.sum_filter]
      have hfil : Finset.univ.filter (fun H : ↥𝒢 ↦ H ≠ G) = Finset.univ.erase G := by
        ext H; simp [and_comm]
      have hsum_eq :
          ∑ H ∈ Finset.univ.erase G, lologConstrainedToggleMatrix 𝒢 θ s G H =
            ∑ H ∈ Finset.univ.filter (fun H : ↥𝒢 ↦
              H ≠ G ∧ (symmDiff G.1 H.1).card = 1),
              (2 * (𝒢.card : ℝ))⁻¹ *
                lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1 := by
        rw [← hfil]
        have h1 :
            ∑ H ∈ Finset.univ.filter (fun H : ↥𝒢 ↦ H ≠ G),
              lologConstrainedToggleMatrix 𝒢 θ s G H =
              ∑ H ∈ Finset.univ.filter (fun H : ↥𝒢 ↦ H ≠ G),
                if (symmDiff G.1 H.1).card = 1 then
                  (2 * (𝒢.card : ℝ))⁻¹ *
                    lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
                else 0 := by
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          have hne : H ≠ G := (Finset.mem_filter.mp hH).2
          simp [lologConstrainedToggleMatrix, hne]
        rw [h1, ← Finset.sum_filter]
        congr 1
        ext H
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsum_eq]
    linarith

/-- Self-transition probability in `lologConstrainedToggleMatrix` is at least `1 / 2`. -/
theorem one_half_le_lologConstrainedToggleMatrix_self {V : Type*} [DecidableEq V] {d : ℕ}
    (𝒢 : Finset (Finset (V × V))) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ)
    (G : ↥𝒢) : (1 / 2 : ℝ) ≤ lologConstrainedToggleMatrix 𝒢 θ s G G := by
  have hsub := lologConstrainedToggleMatrix_offdiag_sum_le 𝒢 θ s G
  have hdiag :
      lologConstrainedToggleMatrix 𝒢 θ s G G =
        1 - ∑ H : ↥𝒢,
          if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
            (2 * (𝒢.card : ℝ))⁻¹ *
              lologConfigProb ({G.1, H.1} : Finset (Finset (V × V))) θ s H.1
          else 0 := by
    simp [lologConstrainedToggleMatrix]
  rw [hdiag]
  linarith

/-- The lazy constrained LOLOG single-edge toggle Markov kernel on `↥𝒢`. -/
def lologConstrainedToggleKernel {V : Type*} [DecidableEq V] {d : ℕ}
    (𝒢 : Finset (Finset (V × V))) [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    Kernel ↥𝒢 ↥𝒢 :=
  lologTransitionKernel (lologConstrainedToggleMatrix 𝒢 θ s)
    (isStochasticMatrix_lologConstrainedToggleMatrix 𝒢 θ s)

/-- Definitional equation for `lologConstrainedToggleKernel`. -/
theorem lologConstrainedToggleKernel_def {V : Type*} [DecidableEq V] {d : ℕ}
    (𝒢 : Finset (Finset (V × V))) [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    lologConstrainedToggleKernel 𝒢 θ s =
      lologTransitionKernel (lologConstrainedToggleMatrix 𝒢 θ s)
        (isStochasticMatrix_lologConstrainedToggleMatrix 𝒢 θ s) := by
  rfl

/-- `lologConstrainedToggleKernel 𝒢 θ s` is a Markov kernel. -/
instance instIsMarkovKernel_lologConstrainedToggleKernel {V : Type*} [DecidableEq V] {d : ℕ}
    (𝒢 : Finset (Finset (V × V))) [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    IsMarkovKernel (lologConstrainedToggleKernel 𝒢 θ s) := by
  rw [lologConstrainedToggleKernel_def]
  exact instIsMarkovKernel_lologTransitionKernel _ _

/-- For any nonempty toggle-connected finite feasible configuration space `𝒢`, sensitivity
vector `θ : Fin d → ℝ`, and statistic vector `s`, the constrained lazy LOLOG Markov kernel
`lologConstrainedToggleKernel 𝒢 θ s` admits a unique stationary distribution `π_star` and satisfies
total-variation and almost-sure Cesàro convergence from every initial probability law `ν`. -/
theorem ae_tendsto_cesaro_lologConstrainedToggleKernel {V : Type*} [DecidableEq V] {d : ℕ}
    (𝒢 : Finset (Finset (V × V))) [MeasurableSpace ↥𝒢] [MeasurableSingletonClass ↥𝒢]
    (h𝒢 : 𝒢.Nonempty) (hConn : IsToggleConnected 𝒢) (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) (ν : Measure ↥𝒢) [IsProbabilityMeasure ν]
    (f : ↥𝒢 → ℝ) :
    ∃ π_star : Measure ↥𝒢,
      IsProbabilityMeasure π_star ∧
      (lologConstrainedToggleKernel 𝒢 θ s).Invariant π_star ∧
      (∀ π', IsProbabilityMeasure π' →
        (lologConstrainedToggleKernel 𝒢 θ s).Invariant π' → π' = π_star) ∧
      Tendsto (fun n : ℕ ↦
        tvDist (((lologConstrainedToggleKernel 𝒢 θ s) ^ n : Kernel ↥𝒢 ↥𝒢) ∘ₘ ν) π_star)
        atTop (𝓝 0) ∧
      ∀ᵐ ω ∂markovChainLaw ν (lologConstrainedToggleKernel 𝒢 θ s),
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, f (ω t)) atTop
          (𝓝 (∑ G : ↥𝒢, f G * π_star.real {G})) := by
  let G₀ : ↥𝒢 := ⟨h𝒢.choose, h𝒢.choose_spec⟩
  have h𝒢_pos : (0 : ℝ) < (𝒢.card : ℝ) := Nat.cast_pos.mpr h𝒢.card_pos
  let p_fn : ↥𝒢 × ↥𝒢 → ℝ :=
    fun p ↦ (2 * (𝒢.card : ℝ))⁻¹ *
      lologConfigProb ({p.1.1, p.2.1} : Finset (Finset (V × V))) θ s p.2.1
  let hne_univ : (Finset.univ : Finset (↥𝒢 × ↥𝒢)).Nonempty := ⟨(G₀, G₀), Finset.mem_univ _⟩
  let m_pair : ℝ := Finset.univ.inf' hne_univ p_fn
  have hm_pos : 0 < m_pair := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact mul_pos (by positivity)
      (lologConfigProb_pos ⟨p.1.1, Finset.mem_insert_self _ _⟩ θ s p.2.1)
  let η : ℝ := min (1 / 2 : ℝ) m_pair
  have hη_pos : 0 < η := lt_min (by norm_num) hm_pos
  refine ae_tendsto_cesaro_ergodicity h𝒢 (lologConstrainedToggleKernel 𝒢 θ s) hConn hη_pos
    ?_ ?_ ν f
  · intro G G' htog
    rw [lologConstrainedToggleKernel_def, lologTransitionKernel_apply_singleton,
      lologConstrainedToggleMatrix_apply_of_toggle 𝒢 θ s htog]
    exact ENNReal.ofReal_le_ofReal
      ((min_le_right _ _).trans (Finset.inf'_le p_fn (Finset.mem_univ (G, G'))))
  · intro G
    rw [lologConstrainedToggleKernel_def, lologTransitionKernel_apply_singleton]
    exact ENNReal.ofReal_le_ofReal
      ((min_le_left _ _).trans (one_half_le_lologConstrainedToggleMatrix_self 𝒢 θ s G))

/-- Two-state reciprocity-constrained configuration space `{∅, {(0, 1), (1, 0)}}` lacking
intermediate single-edge toggles. -/
def reciprocityConfigs : Finset (Finset (Fin 2 × Fin 2)) :=
  {∅, ({((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2))}

private lemma reciprocityConfigs_no_toggle (G G' : ↥reciprocityConfigs) :
    ¬ IsSingleEdgeToggle G.1 G'.1 := by
  intro htog
  have hmem₁ := G.2
  have hmem₂ := G'.2
  simp only [reciprocityConfigs, Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂
  rcases hmem₁ with hG | hG <;> rcases hmem₂ with hG' | hG'
  · rw [hG, hG'] at htog; exact htog.ne rfl
  · rw [hG, hG'] at htog
    rw [isSingleEdgeToggle_iff, ← Finset.bot_eq_empty, bot_symmDiff] at htog
    have hcard : ({((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} :
        Finset (Fin 2 × Fin 2)).card = 2 := Finset.card_pair (by decide)
    omega
  · rw [hG, hG'] at htog
    rw [isSingleEdgeToggle_iff, ← Finset.bot_eq_empty, symmDiff_bot] at htog
    have hcard : ({((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} :
        Finset (Fin 2 × Fin 2)).card = 2 := Finset.card_pair (by decide)
    omega
  · rw [hG, hG'] at htog; exact htog.ne rfl

/-- Without toggle-connectivity (`IsToggleConnected`), a finite configuration set can satisfy
uniform positive lower bounds on all feasible single-edge toggles and self-transitions (even with
`η = 1`) yet fail irreducibility and possess multiple distinct invariant probability measures. -/
theorem reciprocitySubspace_not_irreducible :
    ∃ (m : MeasurableSpace ↥reciprocityConfigs)
      (_ : @MeasurableSingletonClass ↥reciprocityConfigs m)
      (κ : @Kernel ↥reciprocityConfigs ↥reciprocityConfigs m m)
      (_ : @IsMarkovKernel _ _ m m κ) (η : ℝ),
      reciprocityConfigs.Nonempty ∧ 0 < η ∧
      ¬ IsToggleConnected reciprocityConfigs ∧
      (∀ G G' : ↥reciprocityConfigs,
        IsSingleEdgeToggle G.1 G'.1 → ENNReal.ofReal η ≤ κ G {G'}) ∧
      (∀ G : ↥reciprocityConfigs, ENNReal.ofReal η ≤ κ G {G}) ∧
      ¬ @Kernel.IsIrreducible _ m Measure.count κ ∧
      ∃ π₁ π₂ : @Measure ↥reciprocityConfigs m,
        @IsProbabilityMeasure _ m π₁ ∧ @IsProbabilityMeasure _ m π₂ ∧
        @Kernel.Invariant _ m κ π₁ ∧ @Kernel.Invariant _ m κ π₂ ∧ π₁ ≠ π₂ := by
  let G₀_set : Finset (Fin 2 × Fin 2) := ∅
  let G₁_set : Finset (Fin 2 × Fin 2) := {((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))}
  have hG₀_mem : G₀_set ∈ reciprocityConfigs := by simp [reciprocityConfigs, G₀_set]
  have hG₁_mem : G₁_set ∈ reciprocityConfigs := by simp [reciprocityConfigs, G₁_set]
  let G₀ : ↥reciprocityConfigs := ⟨G₀_set, hG₀_mem⟩
  let G₁ : ↥reciprocityConfigs := ⟨G₁_set, hG₁_mem⟩
  have hne₀₁ : G₀ ≠ G₁ := by
    intro h
    have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ G₀.1 := by
      rw [h]
      simp [G₁, G₁_set]
    simp [G₀, G₀_set] at hmem
  let m : MeasurableSpace ↥reciprocityConfigs := ⊤
  have hm : @MeasurableSingletonClass ↥reciprocityConfigs m :=
    ⟨fun _ ↦ trivial⟩
  refine ⟨m, hm, @Kernel.id ↥reciprocityConfigs m, @Kernel.instIsMarkovKernelId _ m, 1,
    ⟨G₀_set, hG₀_mem⟩, one_pos, ?_, ?_, ?_, ?_,
    @Measure.dirac _ m G₀, @Measure.dirac _ m G₁,
    @Measure.dirac.isProbabilityMeasure _ m G₀,
    @Measure.dirac.isProbabilityMeasure _ m G₁, ?_, ?_, ?_⟩
  · intro hconn
    have hpath := (isToggleConnected_iff reciprocityConfigs).mp hconn G₀ G₁
    have hEq : ∀ {A B : ↥reciprocityConfigs},
        Relation.ReflTransGen (fun X Y : ↥reciprocityConfigs ↦ IsSingleEdgeToggle X.1 Y.1) A B →
          A = B := by
      intro A B h
      induction h with
      | refl => rfl
      | tail _ hstep _ => exact False.elim (reciprocityConfigs_no_toggle _ _ hstep)
    exact hne₀₁ (hEq hpath)
  · intro G G' htog
    exact False.elim (reciprocityConfigs_no_toggle G G' htog)
  · intro G
    rw [ENNReal.ofReal_one, Kernel.id_apply, @Measure.dirac_apply_of_mem _ m _ _ rfl]
  · intro hIrr
    have hreach : @Kernel.Reaches _ m (@Kernel.id ↥reciprocityConfigs m) G₀ G₁ :=
      (@Kernel.isIrreducible_count_iff_forall_reaches _ m _).mp hIrr G₀ G₁
    obtain ⟨n, hn⟩ := (@Kernel.reaches_def _ m (@Kernel.id ↥reciprocityConfigs m) G₀ G₁).mp hreach
    have hpow : (@Kernel.id ↥reciprocityConfigs m ^ n) = @Kernel.id ↥reciprocityConfigs m :=
      one_pow n
    rw [hpow, Kernel.id_apply,
      @Measure.dirac_apply' _ m _ _ (hm.measurableSet_singleton G₁),
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne₀₁)] at hn
    exact lt_irrefl 0 hn
  · exact @Measure.id_comp _ m (@Measure.dirac _ m G₀)
  · exact @Measure.id_comp _ m (@Measure.dirac _ m G₁)
  · intro heq
    have h1 : @Measure.dirac ↥reciprocityConfigs m G₀ {G₀} = 1 :=
      @Measure.dirac_apply_of_mem _ m _ _ rfl
    have h0 : @Measure.dirac ↥reciprocityConfigs m G₁ {G₀} = 0 := by
      rw [@Measure.dirac_apply' _ m _ _ (hm.measurableSet_singleton G₀),
        Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne₀₁.symm)]
    rw [heq, h0] at h1
    exact zero_ne_one h1

/-- Constrained LOLOG counterexample on `reciprocityConfigs = {∅, {(0, 1), (1, 0)}}`: for any
parameter dimension `d`, sensitivity vector `θ : Fin d → ℝ`, and statistic vector `s`, the
genuine constrained LOLOG transition kernel `lologConstrainedToggleKernel reciprocityConfigs θ s`
satisfies single-edge toggle positivity vacuously and self-transition positivity with `η = 1 / 2`
(diagonal = `1`), yet fails irreducibility and has distinct invariant probability measures
`Measure.dirac G₀ ≠ Measure.dirac G₁`. -/
theorem reciprocitySubspace_lolog_not_irreducible
    {d : ℕ} (θ : Fin d → ℝ) (s : Finset (Fin 2 × Fin 2) → Fin d → ℝ) :
    let κ := lologConstrainedToggleKernel reciprocityConfigs θ s
    let G₀ : ↥reciprocityConfigs := ⟨∅, by simp [reciprocityConfigs]⟩
    let G₁ : ↥reciprocityConfigs :=
      ⟨{((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))}, by simp [reciprocityConfigs]⟩
    reciprocityConfigs.Nonempty ∧ ¬ IsToggleConnected reciprocityConfigs ∧
      (∀ G G' : ↥reciprocityConfigs,
        IsSingleEdgeToggle G.1 G'.1 → ENNReal.ofReal (1 / 2) ≤ κ G {G'}) ∧
      (∀ G : ↥reciprocityConfigs, ENNReal.ofReal (1 / 2) ≤ κ G {G}) ∧
      (∀ G : ↥reciprocityConfigs, κ G {G} = 1) ∧
      ¬ Kernel.IsIrreducible Measure.count κ ∧
      IsProbabilityMeasure (Measure.dirac G₀) ∧
      IsProbabilityMeasure (Measure.dirac G₁) ∧
      κ.Invariant (Measure.dirac G₀) ∧
      κ.Invariant (Measure.dirac G₁) ∧
      Measure.dirac G₀ ≠ Measure.dirac G₁ := by
  dsimp only
  let G₀ : ↥reciprocityConfigs := ⟨∅, by simp [reciprocityConfigs]⟩
  let G₁ : ↥reciprocityConfigs :=
    ⟨{((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))}, by simp [reciprocityConfigs]⟩
  have hne₀₁ : G₀ ≠ G₁ := by
    intro h
    have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ G₀.1 := by
      rw [h]
      simp [G₁]
    simp [G₀] at hmem
  have hno_card : ∀ G H : ↥reciprocityConfigs, (symmDiff G.1 H.1).card ≠ 1 := by
    intro G H hcard
    exact reciprocityConfigs_no_toggle G H ((isSingleEdgeToggle_iff G.1 H.1).mpr hcard)
  have hmat : ∀ G G' : ↥reciprocityConfigs,
      lologConstrainedToggleMatrix reciprocityConfigs θ s G G' = if G' = G then 1 else 0 := by
    intro G G'
    simp only [lologConstrainedToggleMatrix, Matrix.of_apply]
    split_ifs with hEq hsd
    · have hzero : ∀ H : ↥reciprocityConfigs,
          (if H ≠ G ∧ (symmDiff G.1 H.1).card = 1 then
            (2 * (reciprocityConfigs.card : ℝ))⁻¹ *
              lologConfigProb ({G.1, H.1} : Finset (Finset (Fin 2 × Fin 2))) θ s H.1
          else 0) = 0 := fun H ↦ by
            split_ifs with hbad
            · exact absurd hbad.2 (hno_card G H)
            · rfl
      rw [Finset.sum_eq_zero fun H _ ↦ hzero H, sub_zero]
    · exact absurd hsd (hno_card G G')
    · rfl
  have hκ_eq_id : lologConstrainedToggleKernel reciprocityConfigs θ s = Kernel.id := by
    ext G s_set hs_set
    have hdir : lologConstrainedToggleKernel reciprocityConfigs θ s G = Measure.dirac G := by
      rw [Measure.ext_iff_singleton]
      intro G'
      rw [lologConstrainedToggleKernel_def, lologTransitionKernel_apply_singleton, hmat G G']
      by_cases hEq : G' = G
      · subst hEq; simp
      · simp [hEq]
    rw [hdir, Kernel.id_apply]
  refine ⟨⟨∅, by simp [reciprocityConfigs]⟩, ?_, ?_, ?_, ?_, ?_,
    Measure.dirac.isProbabilityMeasure, Measure.dirac.isProbabilityMeasure, ?_, ?_, ?_⟩
  · intro hconn
    have hpath := (isToggleConnected_iff reciprocityConfigs).mp hconn G₀ G₁
    have hEq : ∀ {A B : ↥reciprocityConfigs},
        Relation.ReflTransGen (fun X Y : ↥reciprocityConfigs ↦ IsSingleEdgeToggle X.1 Y.1) A B →
          A = B := by
      intro A B h
      induction h with
      | refl => rfl
      | tail _ hstep _ => exact False.elim (reciprocityConfigs_no_toggle _ _ hstep)
    exact hne₀₁ (hEq hpath)
  · intro G G' htog
    exact False.elim (reciprocityConfigs_no_toggle G G' htog)
  · intro G
    rw [hκ_eq_id, Kernel.id_apply, Measure.dirac_apply_of_mem rfl]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  · intro G
    rw [hκ_eq_id, Kernel.id_apply, Measure.dirac_apply_of_mem rfl]
  · rw [hκ_eq_id]
    intro hIrr
    have hreach :
        Kernel.Reaches (Kernel.id : Kernel ↥reciprocityConfigs ↥reciprocityConfigs) G₀ G₁ :=
      (Kernel.isIrreducible_count_iff_forall_reaches).mp hIrr G₀ G₁
    obtain ⟨n, hn⟩ := (Kernel.reaches_def G₀ G₁).mp hreach
    have hpow : ((Kernel.id : Kernel ↥reciprocityConfigs ↥reciprocityConfigs) ^ n) = Kernel.id :=
      one_pow n
    rw [hpow, Kernel.id_apply, Measure.dirac_apply' G₀ (measurableSet_singleton G₁),
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne₀₁)] at hn
    exact lt_irrefl 0 hn
  · rw [hκ_eq_id]; exact Measure.id_comp
  · rw [hκ_eq_id]; exact Measure.id_comp
  · intro heq
    have h1 : Measure.dirac G₀ {G₀} = 1 := Measure.dirac_apply_of_mem rfl
    have h0 : Measure.dirac G₁ {G₀} = 0 := by
      rw [Measure.dirac_apply' G₁ (measurableSet_singleton G₀),
        Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne₀₁.symm)]
    rw [heq, h0] at h1
    exact zero_ne_one h1

/-- Three-agent two-link candidate edge pool `{(0, 1), (1, 2)}`. -/
def threeAgentCandEdges : Finset (Fin 3 × Fin 3) :=
  {((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))}

/-- Ergodic convergence instantiation on a three-agent LOLOG supply chain for any discrete
measurable space `(m, hm)` on `↥threeAgentCandEdges.powerset`. -/
theorem threeAgentLolog_ergodic_witness_on
    (m : MeasurableSpace ↥threeAgentCandEdges.powerset)
    (hm : @MeasurableSingletonClass ↥threeAgentCandEdges.powerset m)
    (θ : Fin 2 → ℝ) (s : Finset (Fin 3 × Fin 3) → Fin 2 → ℝ) :
    let _ := m
    let _ := hm
    let κ := lologToggleKernel threeAgentCandEdges θ s
    let ν : Measure ↥threeAgentCandEdges.powerset :=
      Measure.dirac ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    ∃ π_star : Measure ↥threeAgentCandEdges.powerset,
      IsProbabilityMeasure π_star ∧
      κ.Invariant π_star ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π_star) ∧
      Tendsto (fun n : ℕ ↦
        tvDist ((κ ^ n : Kernel ↥threeAgentCandEdges.powerset ↥threeAgentCandEdges.powerset) ∘ₘ ν)
          π_star) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂markovChainLaw ν κ,
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ((ω t).1.card : ℝ)) atTop
          (𝓝 (∑ G : ↥threeAgentCandEdges.powerset, (G.1.card : ℝ) * π_star.real {G})) := by
  let _ := m
  let _ := hm
  let G₀ : ↥threeAgentCandEdges.powerset := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  exact ae_tendsto_cesaro_lologToggleKernel threeAgentCandEdges θ s (Measure.dirac G₀)
    (fun G ↦ (G.1.card : ℝ))

/-- Unconditional existence of the discrete measurable space and stationary ergodic distribution
for the three-agent LOLOG supply chain. -/
theorem threeAgentLolog_ergodic_witness (θ : Fin 2 → ℝ)
    (s : Finset (Fin 3 × Fin 3) → Fin 2 → ℝ) :
    ∃ (m : MeasurableSpace ↥threeAgentCandEdges.powerset)
      (hm : @MeasurableSingletonClass ↥threeAgentCandEdges.powerset m),
      Nonempty (↥threeAgentCandEdges.powerset) ∧
      let _ := m
      let _ := hm
      let κ := lologToggleKernel threeAgentCandEdges θ s
      let ν : Measure ↥threeAgentCandEdges.powerset :=
        Measure.dirac ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
      ∃ π_star : Measure ↥threeAgentCandEdges.powerset,
        IsProbabilityMeasure π_star ∧
        κ.Invariant π_star ∧
        (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π_star) ∧
        ∀ᵐ ω ∂markovChainLaw ν κ,
          Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ((ω t).1.card : ℝ)) atTop
            (𝓝 (∑ G : ↥threeAgentCandEdges.powerset, (G.1.card : ℝ) * π_star.real {G})) := by
  let m : MeasurableSpace ↥threeAgentCandEdges.powerset := ⊤
  have hm : @MeasurableSingletonClass ↥threeAgentCandEdges.powerset m := ⟨fun _ ↦ trivial⟩
  obtain ⟨π_star, hπp, hπi, hπu, _, hae⟩ :=
    threeAgentLolog_ergodic_witness_on m hm θ s
  exact ⟨m, hm, ⟨⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩,
    π_star, hπp, hπi, hπu, hae⟩

end Papers.arxiv_2601_11566

end
