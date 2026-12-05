module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Lapidoth, Baohua Ni, Ligong Wang, "The
   Equivalence of Causal and Noncausal State Information on Bipartite Networks With
   State-Cognizant Receivers", arXiv:2604.25504 (v1), https://arxiv.org/abs/2604.25504. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Typicality
public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2604_25504.Defs
public import TauCeti.Data.Fintype.Fiber

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Process.Occupation

/-!
# State Processes, Occurrence-Rank Bijection, and WLLN Verification

Formalizes the state-occurrence ranking bijection $\tilde{g}(i) = (s_i, N(s_i \mid s^i))$
using `Function.occCount`, the full-support state weak law of large numbers `SatisfiesStateWLLN`
(Equation (1)), and explicit proofs that both full-support IID processes
(`iidStateLaw`) and irreducible finite-state Markov processes (`markovStateLaw`, matching the
ergodic Markov remark citing Durrett) satisfy `SatisfiesStateWLLN` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_25504.prefixRank`, `Papers.arxiv_2604_25504.prefixStateCount`,
  `Papers.arxiv_2604_25504.occCount_statePrefix`,
  `Papers.arxiv_2604_25504.StateOccurrenceIdx`,
  `Papers.arxiv_2604_25504.stateTimeEquiv`.
- `Papers.arxiv_2604_25504.SatisfiesStateWLLN`,
  `Papers.arxiv_2604_25504.iidStateLaw`,
  `Papers.arxiv_2604_25504.satisfiesStateWLLN_iidStateLaw`.
- `Papers.arxiv_2604_25504.markovStateLaw`,
  `Papers.arxiv_2604_25504.satisfiesEmpiricalWLLN_markovStateLaw_of_isUnichain`,
  `Papers.arxiv_2604_25504.satisfiesStateWLLN_markovStateLaw_of_isIrreducible`,
  `Papers.arxiv_2604_25504.satisfiesStateWLLN_matrixMarkov_of_isIrreducible`.

## Source correspondence

In `arxiv.tex` (`arXiv:2604.25504v1`):
- Section 2, Equation (1) (`\label{eq:WLLN}`, lines 267–274): `SatisfiesStateWLLN`,
  `iidStateLaw`, `satisfiesStateWLLN_iidStateLaw`, `markovStateLaw`,
  `satisfiesEmpiricalWLLN_markovStateLaw_of_isUnichain`,
  `satisfiesStateWLLN_markovStateLaw_of_isIrreducible`,
  `satisfiesStateWLLN_matrixMarkov_of_isIrreducible`.
- Section 3, Equations (14)–(17) (lines 579–596): `prefixRank`, `prefixStateCount`,
  `occCount_statePrefix`, `prefixStateCount_self_eq_prefixRank_add_one`, `prefixRank_lt_occCount`,
  `prefixRank_lt_of_lt`, `eq_of_state_eq_of_prefixRank_eq`, `existsUnique_index_of_lt_occCount`,
  `StateOccurrenceIdx`, `stateTimeEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2604_25504

/-! ### Prefix occurrence ranks and state-time grouping bijection -/

section PrefixRanks

variable {S : Type*} {n : ℕ}

/-- Zero-indexed occurrence rank of `sSeq i` strictly before time `i`: the number of indices
`t < i` with `sSeq t = sSeq i`. -/
def prefixRank (sSeq : Fin n → S) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin n ↦ t < i ∧ sSeq t = sSeq i).card

/-- Definitional unfolding of `prefixRank`. -/
lemma prefixRank_def (sSeq : Fin n → S) (i : Fin n) :
    prefixRank sSeq i = by
      classical
      exact (Finset.univ.filter fun t : Fin n ↦ t < i ∧ sSeq t = sSeq i).card := rfl

/-- Number of occurrences $N(s \mid s^i)$ of state `s` in `sSeq` up to and including time `i`. -/
def prefixStateCount (s : S) (sSeq : Fin n → S) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin n ↦ t ≤ i ∧ sSeq t = s).card

/-- Definitional unfolding of `prefixStateCount`. -/
lemma prefixStateCount_def (s : S) (sSeq : Fin n → S) (i : Fin n) :
    prefixStateCount s sSeq i = by
      classical
      exact (Finset.univ.filter fun t : Fin n ↦ t ≤ i ∧ sSeq t = s).card := rfl

/-- The occurrence count `Function.occCount` of `s` in the causal prefix `statePrefix sSeq i`
equals `prefixStateCount s sSeq i` ($N(s \mid s^i)$). -/
theorem occCount_statePrefix (s : S) (sSeq : Fin n → S) (i : Fin n) :
    Function.occCount (statePrefix sSeq i) s = prefixStateCount s sSeq i := by
  classical
  rw [Function.occCount_eq_card_filter, prefixStateCount]
  refine Finset.card_bij (fun (t : Fin (i.1 + 1)) _ ↦ (⟨t.1, Nat.lt_of_lt_of_le t.2 i.2⟩ : Fin n))
    (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h)) (fun t ht ↦ ?_)
  · rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp t.2, ht.2⟩
  · rw [Finset.mem_filter] at ht
    refine ⟨⟨t.1, Nat.lt_succ_of_le ht.2.1⟩, ?_, Fin.ext rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ht.2.2⟩

/-- The inclusive prefix count $N(s_i \mid s^i)$ of the current state `sSeq i` up to time `i`
equals `prefixRank sSeq i + 1`. -/
theorem prefixStateCount_self_eq_prefixRank_add_one (sSeq : Fin n → S) (i : Fin n) :
    prefixStateCount (sSeq i) sSeq i = prefixRank sSeq i + 1 := by
  classical
  simp only [prefixStateCount, prefixRank]
  have hset : (Finset.univ.filter fun t : Fin n ↦ t ≤ i ∧ sSeq t = sSeq i) =
      insert i (Finset.univ.filter fun t : Fin n ↦ t < i ∧ sSeq t = sSeq i) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun ⟨hle, hs⟩ ↦ (lt_or_eq_of_le hle).elim (fun hlt ↦ Or.inr ⟨hlt, hs⟩) Or.inl,
      fun h ↦ h.elim (fun h ↦ ⟨h ▸ le_rfl, h ▸ rfl⟩) fun ⟨hlt, hs⟩ ↦ ⟨le_of_lt hlt, hs⟩⟩
  rw [hset, Finset.card_insert_of_notMem]; simp

/-- The strict prefix rank `prefixRank sSeq i` is strictly less than
`Function.occCount sSeq (sSeq i)` ($N(s_i \mid s^n)$). -/
theorem prefixRank_lt_occCount (sSeq : Fin n → S) (i : Fin n) :
    prefixRank sSeq i < Function.occCount sSeq (sSeq i) := by
  classical
  rw [← Nat.add_one_le_iff, ← prefixStateCount_self_eq_prefixRank_add_one,
    Function.occCount_eq_card_filter]
  exact Finset.card_le_card fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.2

/-- If `i < j` and `sSeq i = sSeq j`, then `prefixRank sSeq i < prefixRank sSeq j`. -/
theorem prefixRank_lt_of_lt {sSeq : Fin n → S} {i j : Fin n}
    (hij : i < j) (hs : sSeq i = sSeq j) : prefixRank sSeq i < prefixRank sSeq j := by
  classical
  rw [← Nat.add_one_le_iff, ← prefixStateCount_self_eq_prefixRank_add_one]
  refine Finset.card_le_card fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨lt_of_le_of_lt ht.1 hij, ht.2.trans hs⟩

/-- The state-occurrence index map $i \mapsto (s_i, \mathrm{prefixRank}(s^n, i))$ is injective: if
`sSeq i = sSeq j` and `prefixRank sSeq i = prefixRank sSeq j`, then `i = j`. -/
theorem eq_of_state_eq_of_prefixRank_eq {sSeq : Fin n → S} {i j : Fin n}
    (hs : sSeq i = sSeq j) (hr : prefixRank sSeq i = prefixRank sSeq j) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd hr (ne_of_lt (prefixRank_lt_of_lt hij hs))
  · rfl
  · exact absurd hr.symm (ne_of_lt (prefixRank_lt_of_lt hji hs.symm))

/-- For every state `s` and rank `r < Function.occCount sSeq s`, there exists a unique time index
`i : Fin n` at which `sSeq i = s` and `prefixRank sSeq i = r`. -/
theorem existsUnique_index_of_lt_occCount (sSeq : Fin n → S) (s : S) {r : ℕ}
    (hr : r < Function.occCount sSeq s) : ∃! i : Fin n, sSeq i = s ∧ prefixRank sSeq i = r := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ sSeq i = s
  have hcardA : A.card = Function.occCount sSeq s := (Function.occCount_eq_card_filter sSeq s).symm
  let f : A → Fin (Function.occCount sSeq s) := fun i ↦
    ⟨prefixRank sSeq i.1, by
      have hi : sSeq i.1 = s := (Finset.mem_filter.mp i.2).2
      simpa [hi] using prefixRank_lt_occCount sSeq i.1⟩
  have hfinj : Function.Injective f := fun i₁ i₂ hfeq ↦ Subtype.ext <|
    eq_of_state_eq_of_prefixRank_eq
      ((Finset.mem_filter.mp i₁.2).2.trans (Finset.mem_filter.mp i₂.2).2.symm)
      (Fin.mk.inj_iff.mp hfeq)
  have hcard : Fintype.card A = Fintype.card (Fin (Function.occCount sSeq s)) := by
    rw [Fintype.card_coe, Fintype.card_fin, hcardA]
  obtain ⟨⟨i, hi⟩, hfi⟩ :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩).2 ⟨r, hr⟩
  have his : sSeq i = s := (Finset.mem_filter.mp hi).2
  refine ⟨i, ⟨his, Fin.mk.inj_iff.mp hfi⟩, fun j ⟨hjs, hjr⟩ ↦ ?_⟩
  exact eq_of_state_eq_of_prefixRank_eq
    (hjs.trans his.symm) (hjr.trans (Fin.mk.inj_iff.mp hfi).symm)

/-- State-occurrence index type $\coprod_{s \in \mathcal{S}} \mathrm{Fin}(N(s \mid s^n))$ pairing
each state $s \in \mathcal{S}$ with an occurrence rank $j \in \{0, \dots, N(s \mid s^n) - 1\}$. -/
abbrev StateOccurrenceIdx (sSeq : Fin n → S) : Type _ :=
  Σ s : S, Fin (Function.occCount sSeq s)

private lemma stateOccurrenceIdx_ext {sSeq : Fin n → S} {p q : StateOccurrenceIdx sSeq}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨s₁, ⟨r₁, hr₁⟩⟩; rcases q with ⟨s₂, ⟨r₂, hr₂⟩⟩
  dsimp at h1 h2; subst h1; subst h2; rfl

/-- The state-occurrence grouping bijection
$\tilde{g} : \mathrm{Fin}\,n \simeq \coprod_{s \in \mathcal{S}} \mathrm{Fin}(N(s \mid s^n))$
mapping each time index $i \in \mathrm{Fin}\,n$ to its state value $s_i$ paired with its 0-indexed
occurrence rank `prefixRank sSeq i` up to time `i`. -/
def stateTimeEquiv (sSeq : Fin n → S) : Fin n ≃ StateOccurrenceIdx sSeq where
  toFun i := ⟨sSeq i, ⟨prefixRank sSeq i, prefixRank_lt_occCount sSeq i⟩⟩
  invFun p := (existsUnique_index_of_lt_occCount sSeq p.1 p.2.2).choose
  left_inv i :=
    ((existsUnique_index_of_lt_occCount sSeq (sSeq i)
      (prefixRank_lt_occCount sSeq i)).choose_spec.2 i ⟨rfl, rfl⟩).symm
  right_inv p := by
    have hspec := (existsUnique_index_of_lt_occCount sSeq p.1 p.2.2).choose_spec.1
    exact stateOccurrenceIdx_ext hspec.1 hspec.2

/-- First component of `stateTimeEquiv sSeq i`. -/
@[simp, grind =] lemma stateTimeEquiv_apply_fst (sSeq : Fin n → S) (i : Fin n) :
    (stateTimeEquiv sSeq i).1 = sSeq i := rfl

/-- Occurrence-rank value of the second component of `stateTimeEquiv sSeq i`. -/
@[simp, grind =] lemma stateTimeEquiv_apply_snd_val (sSeq : Fin n → S) (i : Fin n) :
    (stateTimeEquiv sSeq i).2.1 = prefixRank sSeq i := rfl

/-- The state of `sSeq` at time `(stateTimeEquiv sSeq).symm p` equals `p.1`. -/
theorem state_stateTimeEquiv_symm (sSeq : Fin n → S) (p : StateOccurrenceIdx sSeq) :
    sSeq ((stateTimeEquiv sSeq).symm p) = p.1 :=
  (existsUnique_index_of_lt_occCount sSeq p.1 p.2.2).choose_spec.1.1

/-- The occurrence rank `prefixRank sSeq` at time `(stateTimeEquiv sSeq).symm p` equals `p.2.1`. -/
@[simp, grind =] theorem prefixRank_stateTimeEquiv_symm (sSeq : Fin n → S)
    (p : StateOccurrenceIdx sSeq) : prefixRank sSeq ((stateTimeEquiv sSeq).symm p) = p.2.1 :=
  (existsUnique_index_of_lt_occCount sSeq p.1 p.2.2).choose_spec.1.2

/-- Characterization of `(stateTimeEquiv sSeq).symm p = i` via state value and occurrence rank. -/
theorem stateTimeEquiv_symm_eq_iff (sSeq : Fin n → S) (p : StateOccurrenceIdx sSeq) (i : Fin n) :
    (stateTimeEquiv sSeq).symm p = i ↔ sSeq i = p.1 ∧ prefixRank sSeq i = p.2.1 := by
  refine ⟨?_, fun ⟨hs, hr⟩ ↦ eq_of_state_eq_of_prefixRank_eq
    ((state_stateTimeEquiv_symm sSeq p).trans hs.symm)
    ((prefixRank_stateTimeEquiv_symm sSeq p).trans hr.symm)⟩
  rintro rfl; exact ⟨state_stateTimeEquiv_symm sSeq p, prefixRank_stateTimeEquiv_symm sSeq p⟩

end PrefixRanks

/-! ### Weak Law of Large Numbers for IID and ergodic Markov state processes -/

section WLLNVerification

/-- Full-support Weak Law of Large Numbers condition (Equation (1)):
`P_S` has full support on `S` (`∀ s, P_S s ≠ 0`) and `stateLaw` satisfies the empirical weak law
`InformationTheory.SatisfiesEmpiricalWLLN stateLaw P_S`. -/
def SatisfiesStateWLLN {S : Type*} (stateLaw : ∀ n : ℕ, PMF (Fin n → S)) (P_S : PMF S) : Prop :=
  (∀ s : S, P_S s ≠ 0) ∧ InformationTheory.SatisfiesEmpiricalWLLN stateLaw P_S

/-- Definitional unfolding of `SatisfiesStateWLLN`. -/
lemma satisfiesStateWLLN_def {S : Type*} (stateLaw : ∀ n : ℕ, PMF (Fin n → S)) (P_S : PMF S) :
    SatisfiesStateWLLN stateLaw P_S =
      ((∀ s : S, P_S s ≠ 0) ∧ InformationTheory.SatisfiesEmpiricalWLLN stateLaw P_S) := rfl

/-- Equivalence characterization of `SatisfiesStateWLLN`. -/
@[simp, grind =] lemma satisfiesStateWLLN_iff {S : Type*}
    {stateLaw : ∀ n : ℕ, PMF (Fin n → S)} {P_S : PMF S} :
    SatisfiesStateWLLN stateLaw P_S ↔
      (∀ s : S, P_S s ≠ 0) ∧ InformationTheory.SatisfiesEmpiricalWLLN stateLaw P_S := Iff.rfl

/-- Independent and identically distributed (IID) state sequence law with single-letter marginal
`P_S`. -/
def iidStateLaw {S : Type*} (P_S : PMF S) (n : ℕ) : PMF (Fin n → S) :=
  PMF.pi (fun _ : Fin n ↦ P_S)

/-- Definitional unfolding of `iidStateLaw`. -/
lemma iidStateLaw_def {S : Type*} (P_S : PMF S) (n : ℕ) :
    iidStateLaw P_S n = PMF.pi (fun _ : Fin n ↦ P_S) := rfl

/-- Pointwise evaluation of `iidStateLaw`. -/
@[simp, grind =] lemma iidStateLaw_apply {S : Type*} (P_S : PMF S) (n : ℕ) (sSeq : Fin n → S) :
    iidStateLaw P_S n sSeq = ∏ i : Fin n, P_S (sSeq i) := PMF.pi_apply _ sSeq

/-- Every full-support IID state sequence law `iidStateLaw P_S` satisfies `SatisfiesStateWLLN`. -/
theorem satisfiesStateWLLN_iidStateLaw {S : Type*} [Finite S]
    (P_S : PMF S) (hsupp : ∀ s : S, P_S s ≠ 0) :
    SatisfiesStateWLLN (iidStateLaw P_S) P_S :=
  ⟨hsupp, InformationTheory.satisfiesEmpiricalWLLN_pi_const P_S⟩

private lemma measurable_prefixEval (S : Type*) [MeasurableSpace S] (n : ℕ) :
    Measurable (fun (ω : ℕ → S) (i : Fin n) ↦ ω i.1) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

private instance instIsProbabilityMeasureMapPrefixEval {S : Type*} [MeasurableSpace S]
    (ν : Measure S) (κ : Kernel S S) [IsProbabilityMeasure ν] [IsMarkovKernel κ] (n : ℕ) :
    IsProbabilityMeasure ((markovChainLaw ν κ).map fun (ω : ℕ → S) (i : Fin n) ↦ ω i.1) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_prefixEval S n).aemeasurable).mpr
    inferInstance

/-- Finite-horizon blocklength-`n` state sequence PMF extracted from a homogeneous Markov chain on
a countable measurable space `S` with initial distribution `ν` and Markov kernel `κ`. -/
def markovStateLaw {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (ν : Measure S) (κ : Kernel S S) [IsProbabilityMeasure ν] [IsMarkovKernel κ]
    (n : ℕ) : PMF (Fin n → S) :=
  ((markovChainLaw ν κ).map fun (ω : ℕ → S) (i : Fin n) ↦ ω i.1).toPMF

/-- Definitional unfolding of `markovStateLaw`. -/
lemma markovStateLaw_def {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (ν : Measure S) (κ : Kernel S S) [IsProbabilityMeasure ν] [IsMarkovKernel κ] (n : ℕ) :
    markovStateLaw ν κ n =
      ((markovChainLaw ν κ).map fun (ω : ℕ → S) (i : Fin n) ↦ ω i.1).toPMF := rfl

private lemma toOuterMeasure_markovStateLaw_toReal {S : Type*} [MeasurableSpace S] [Finite S]
    [MeasurableSingletonClass S] (ν : Measure S) (κ : Kernel S S)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] (n : ℕ) (E : Set (Fin n → S)) :
    ((markovStateLaw ν κ n).toOuterMeasure E).toReal =
      (markovChainLaw ν κ).real ((fun (ω : ℕ → S) (i : Fin n) ↦ ω i.1) ⁻¹' E) := by
  classical
  have hE : MeasurableSet E := Set.Finite.measurableSet (Set.toFinite E)
  rw [markovStateLaw_def, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE,
    Measure.toPMF_toMeasure, Measure.real_def, Measure.map_apply (measurable_prefixEval S n) hE]

/-- Empirical WLLN for any finite-state unichain Markov chain `markovChainLaw ν κ` relative to its
unique stationary distribution `hκ.stationary.toPMF`. -/
theorem satisfiesEmpiricalWLLN_markovStateLaw_of_isUnichain {S : Type*} [MeasurableSpace S]
    [Finite S] [MeasurableSingletonClass S] (ν : Measure S) (κ : Kernel S S)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] (hκ : κ.IsUnichain) :
    InformationTheory.SatisfiesEmpiricalWLLN (markovStateLaw ν κ)
      (@Measure.toPMF S _ _ _ hκ.stationary hκ.isProbabilityMeasure_stationary) := by
  intro s ε hε
  have hp_eq :
      ((@Measure.toPMF S _ _ _ hκ.stationary hκ.isProbabilityMeasure_stationary) s).toReal =
        hκ.stationary.real {s} := rfl
  have hae : ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (visitCount ω s n : ℝ) / n)
        atTop (nhds (hκ.stationary.real {s})) := by
    filter_upwards [hκ.ae_tendsto_visitCount_div_markovChainLaw ν s] with ω hω
    exact (tendsto_visitCount_shift_iterate_div_iff ω s 1 (hκ.stationary.real {s})).mp hω
  have hmeas : ∀ n : ℕ, Measurable (fun ω : ℕ → S ↦ (visitCount ω s n : ℝ) / n) := fun n ↦ by
    classical
    have hsum : (fun ω : ℕ → S ↦ (visitCount ω s n : ℝ) / n) =
        fun ω ↦ (∑ i : Fin n, ({ω | ω i.1 = s}.indicator (fun _ ↦ (1 : ℝ)) ω)) / (n : ℝ) := by
      ext ω
      rw [visitCount_def, Function.occCount_eq_sum]
      simp [Set.indicator_apply]
    rw [hsum]
    refine Measurable.div_const (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) (n : ℝ)
    exact measurable_const.indicator
      ((measurableSet_singleton s).preimage (measurable_pi_apply i.1))
  have htm := (tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmeas n).aestronglyMeasurable) hae)) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htm
    (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ ?_
  rw [toOuterMeasure_markovStateLaw_toReal]
  refine measureReal_mono fun ω hω ↦ ?_
  have hfreq :
      InformationTheory.empiricalFreq (fun i : Fin n ↦ ω i.1) s =
        (visitCount ω s n : ℝ) / n := by
    rw [InformationTheory.empiricalFreq_def, visitCount_def]
  rw [Set.mem_preimage, Set.mem_ofPred_eq, hfreq, hp_eq] at hω
  exact le_of_lt (by simpa [Real.dist_eq] using hω)

/-- Every finite-state irreducible Markov kernel `κ` satisfies `SatisfiesStateWLLN` relative to
its full-support unique stationary distribution `hκ.stationary.toPMF`. -/
theorem satisfiesStateWLLN_markovStateLaw_of_isIrreducible {S : Type*} [MeasurableSpace S]
    [Nonempty S] [Finite S] [MeasurableSingletonClass S] (ν : Measure S) (κ : Kernel S S)
    [IsProbabilityMeasure ν] [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ] :
    let hκ : κ.IsUnichain := Kernel.isUnichain_of_isIrreducible κ
    SatisfiesStateWLLN (markovStateLaw ν κ)
      (@Measure.toPMF S _ _ _ hκ.stationary hκ.isProbabilityMeasure_stationary) := by
  let hκ : κ.IsUnichain := Kernel.isUnichain_of_isIrreducible κ
  let _ := hκ.isProbabilityMeasure_stationary
  refine ⟨fun s ↦ ?_, satisfiesEmpiricalWLLN_markovStateLaw_of_isUnichain ν κ hκ⟩
  have huniv : hκ.uniqueClosedClass = Set.univ := by
    obtain ⟨y₀⟩ := ‹Nonempty S›
    have hall : κ.communicatingClass y₀ = Set.univ := by
      ext z
      simpa [Kernel.mem_communicatingClass_iff] using
        Kernel.isIrreducible_count_iff_forall_communicates.mp ‹_› y₀ z
    have hcl : κ.IsClosedSet Set.univ := by rw [Kernel.isClosedSet_def]; intro x _; simp
    exact (hκ.uniqueClosedClass_eq ⟨⟨y₀, hall.symm⟩, hall ▸ hcl⟩).symm
  have hpos : 0 < hκ.stationary {s} :=
    (hκ.stationary_apply_singleton_pos_iff s).mpr (by rw [huniv]; trivial)
  simpa [Measure.toPMF_apply] using hpos.ne'

/-- Finite-horizon state sequence PMF of a finite-state Markov chain specified by initial
distribution `ν₀ : PMF S` and row-stochastic transition matrix `P : Matrix S S ℝ`. -/
def matrixMarkovStateLaw {S : Type*} [Fintype S] [DecidableEq S]
    (ν₀ : PMF S) {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P) (n : ℕ) : PMF (Fin n → S) :=
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  markovStateLaw ν₀.toMeasure (Matrix.rowStochastic.toKernel hStoch.toRowStochastic) n

/-- Every irreducible finite-state Markov chain specified by a row-stochastic matrix `P` and
initial distribution `ν₀ : PMF S` satisfies `SatisfiesStateWLLN` relative to the unique stationary
distribution `P_S` of `P`. -/
theorem satisfiesStateWLLN_matrixMarkov_of_isIrreducible {S : Type*} [Nonempty S] [Fintype S]
    [DecidableEq S] (ν₀ : PMF S) {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) :
    SatisfiesStateWLLN (matrixMarkovStateLaw ν₀ hStoch)
      (hIrr.isUnichain hStoch).isProbDist_stationary.toPMF := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let κ := Matrix.rowStochastic.toKernel hStoch.toRowStochastic
  have hP := hIrr.isUnichain hStoch
  have hκ := (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hStoch).mp hP
  have hstat_eq : hP.isProbDist_stationary.toPMF =
      @Measure.toPMF S _ _ _ hκ.stationary hκ.isProbabilityMeasure_stationary := by
    let _ := hκ.isProbabilityMeasure_stationary
    ext s
    have hs1 : (hP.isProbDist_stationary.toPMF s).toReal = hP.stationary s :=
      hP.isProbDist_stationary.toReal_toPMF_apply s
    have hs2 : ((@Measure.toPMF S _ _ _ hκ.stationary
        hκ.isProbabilityMeasure_stationary) s).toReal = hκ.stationary.real {s} := rfl
    have hreal : (hP.isProbDist_stationary.toPMF s).toReal =
        ((@Measure.toPMF S _ _ _ hκ.stationary hκ.isProbabilityMeasure_stationary) s).toReal := by
      rw [hs1, hs2, hP.stationary_eq_toKernel_stationary s]
    exact (ENNReal.toReal_eq_toReal_iff'
      (PMF.apply_ne_top _ s) (PMF.apply_ne_top _ s)).mp hreal
  rw [hstat_eq]
  refine ⟨fun s ↦ ?_, satisfiesEmpiricalWLLN_markovStateLaw_of_isUnichain ν₀.toMeasure κ hκ⟩
  have hpos_real : 0 < hκ.stationary.real {s} := by
    rw [← hP.stationary_eq_toKernel_stationary s]
    exact (hP.stationary_pos_iff_mem_uniqueClosedClass s).mpr
      ((hIrr.uniqueClosedClass_eq_univ hP).symm ▸ Set.mem_univ s)
  rw [Measure.real_def, ENNReal.toReal_pos_iff] at hpos_real
  simpa [Measure.toPMF_apply] using hpos_real.1.ne'

end WLLNVerification

end Papers.arxiv_2604_25504
