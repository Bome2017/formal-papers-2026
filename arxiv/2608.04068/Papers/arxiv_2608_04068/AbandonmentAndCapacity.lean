module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Tail-Calibrated
   Soft-Output GRAND for Finite-Memory Noise-Effect Posteriors", arXiv:2608.04068 (v1),
   https://arxiv.org/abs/2608.04068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2608_04068.Defs
public import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Topology.Instances.ZMod
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.Tail.ShiftInvariant

/-!
# Ambient-Tail Abandonment Bound and Stationary-Ergodic Capacity Achievability

Formalization of full GRAND and abandoned GRAND hard-output block decoding, the regular conditional
noise-effect posterior `condNoisePosterior`, the canonical nonincreasing posterior query order
`canonicalPosteriorOrder`, Theorem 4 (`posterior_tail_abandonment`, the ambient-tail abandonment
error bound), vanishing block-error transfer, unconditional capacity achievability of full GRAND
and abandoned GRAND over binary additive stationary-ergodic noise channels below `1 - H(Z)`, and
a concrete non-degenerate Bernoulli(`1/4`) stationary-ergodic witness.

## Main declarations

* `Papers.arxiv_2608_04068.grandDecodePrefix`, `Papers.arxiv_2608_04068.fullGrandDecode`,
  `Papers.arxiv_2608_04068.fullGrandDecode_isML`,
  `Papers.arxiv_2608_04068.grandDecodePrefix_eq_fullGrandDecode_of_mem`: prefix-abandoned and
  full GRAND decoders, ML optimality under nonincreasing ordering, and query-prefix agreement.
* `Papers.arxiv_2608_04068.fullGrandBlockErrorProb`,
  `Papers.arxiv_2608_04068.abandonedGrandBlockErrorProb`,
  `Papers.arxiv_2608_04068.condNoisePosterior`,
  `Papers.arxiv_2608_04068.canonicalPosteriorOrder`: block error probabilities, regular
  conditional noise-effect posterior, and measurable nonincreasing posterior enumeration.
* `Papers.arxiv_2608_04068.posterior_tail_abandonment`,
  `Papers.arxiv_2608_04068.posterior_tail_abandonment_canonicalOrder`,
  `Papers.arxiv_2608_04068.tendsto_abandonedGrandBlockErrorProb_zero`: Theorem 4 ambient-tail
  disintegration, abandonment block-error bound `P_e^{ab}(n) ≤ P_e^{full}(n) + ε_n`, and
  vanishing-error transfer.
* `Papers.arxiv_2608_04068.binaryEntropyRateBits`,
  `Papers.arxiv_2608_04068.tendsto_blockShannonEntropyBits_div`,
  `Papers.arxiv_2608_04068.tendsto_ambientTailMass_stationaryErgodic_zero`,
  `Papers.arxiv_2608_04068.tendsto_fullGrand_stationaryErgodic_error_zero`,
  `Papers.arxiv_2608_04068.tendsto_abandonedGrand_stationaryErgodic_error_zero`,
  `Papers.arxiv_2608_04068.tendsto_abandonedGrand_guessworkThreshold_error_zero`,
  `Papers.arxiv_2608_04068.bernoulli_quarter_stationary_ergodic_nonvacuous`: stationary-ergodic
  noise entropy rate in bits, Shannon–McMillan–Breiman tail vanishing, unconditional random-coding
  capacity achievability below `1 - H(Z)`, and concrete Bernoulli(`1/4`) shift witness.

## Source correspondence

From `main.tex` (`arXiv:2608.04068v1`):
* Section 1.2 (`GRAND and GRANDAB`, lines 142–165): `grandDecodePrefix`, `fullGrandDecode`,
  `fullGrandDecode_isML`, `tendsto_abandonedGrand_guessworkThreshold_error_zero`.
* Section 3.3, Theorem 4 (`\label{thm:posterior_tail_abandonment}`, lines 921–975):
  `posterior_tail_abandonment`,
  `posterior_tail_abandonment_canonicalOrder`, `tendsto_abandonedGrandBlockErrorProb_zero`,
  `tendsto_fullGrand_stationaryErgodic_error_zero`,
  `tendsto_abandonedGrand_stationaryErgodic_error_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_04068

open Filter Finset Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

/-! ### Full GRAND and prefix-abandoned GRAND decoders -/

section Decoders

/-- Prefix-abandoned GRAND hard-output decoder stopping after at most `q` queries along `zOrd`:
returns `some (y ⊕ z^{(j*)})` for `j* = min J_q` when `J_q` is nonempty, and `none` otherwise. -/
def grandDecodePrefix {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) : Option (Fin n → ZMod 2) :=
  if h : (hitIndices y C zOrd q).Nonempty then
    some (noiseEffect y (zOrd ((hitIndices y C zOrd q).min' h)))
  else none

/-- Definitional unfolding of `grandDecodePrefix`. -/
lemma grandDecodePrefix_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    grandDecodePrefix y C zOrd q = if h : (hitIndices y C zOrd q).Nonempty then
      some (noiseEffect y (zOrd ((hitIndices y C zOrd q).min' h))) else none := by rfl

@[simp]
lemma grandDecodePrefix_eq_none_iff {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    grandDecodePrefix y C zOrd q = none ↔ hitIndices y C zOrd q = ∅ := by
  rw [grandDecodePrefix_def]; split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Full GRAND decoder querying all `2^n` binary noise effects along `zOrd` without abandonment. -/
def fullGrandDecode {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) : Option (Fin n → ZMod 2) :=
  grandDecodePrefix y C zOrd (2 ^ n)

/-- Definitional unfolding of `fullGrandDecode`. -/
lemma fullGrandDecode_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) :
    fullGrandDecode y C zOrd = grandDecodePrefix y C zOrd (2 ^ n) := by rfl

/-- Clamping the query budget `q` at `2^n` leaves `queriedSet` unchanged. -/
lemma queriedSet_min_two_pow {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    queriedSet zOrd (min q (2 ^ n)) = queriedSet zOrd q := by
  ext z; simp [mem_queriedSet_iff, (zOrd.symm z).2]

/-- Clamping the query budget `q` at `2^n` leaves `grandDecodePrefix` unchanged. -/
lemma grandDecodePrefix_min_two_pow {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    grandDecodePrefix y C zOrd (min q (2 ^ n)) = grandDecodePrefix y C zOrd q := by
  have hhit : hitIndices y C zOrd (min q (2 ^ n)) = hitIndices y C zOrd q := by
    ext j; simp [mem_hitIndices_iff, j.2]
  simp only [grandDecodePrefix_def, hhit]

/-- Any codeword returned by `grandDecodePrefix` belongs to the codebook `C`. -/
lemma mem_of_grandDecodePrefix_eq_some {n : ℕ} {y c : Fin n → ZMod 2}
    {C : Finset (Fin n → ZMod 2)} {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)} {q : ℕ}
    (hdec : grandDecodePrefix y C zOrd q = some c) : c ∈ C := by
  rw [grandDecodePrefix_def] at hdec; split_ifs at hdec with h
  injection hdec with hc
  exact hc ▸ ((mem_hitIndices_iff y C zOrd q _).mp (Finset.min'_mem _ h)).2

/-- When `zOrd` enumerates noise effects in nonincreasing `pi`-order, `fullGrandDecode` returns
a maximum-posterior codeword in `C`. -/
theorem fullGrandDecode_isML {n : ℕ} {y cHat : Fin n → ZMod 2} {C : Finset (Fin n → ZMod 2)}
    {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)} {pi : (Fin n → ZMod 2) → ℝ}
    (hanti : Antitone (pi ∘ zOrd)) (hdec : fullGrandDecode y C zOrd = some cHat) :
    cHat ∈ C ∧ ∀ c ∈ C, pi (noiseEffect y c) ≤ pi (noiseEffect y cHat) := by
  refine ⟨mem_of_grandDecodePrefix_eq_some hdec, fun c hc ↦ ?_⟩
  rw [fullGrandDecode_def, grandDecodePrefix_def] at hdec; split_ifs at hdec with h
  injection hdec with hcHat
  have hj : zOrd.symm (noiseEffect y c) ∈ hitIndices y C zOrd (2 ^ n) :=
    (mem_hitIndices_iff y C zOrd (2 ^ n) _).mpr ⟨(zOrd.symm (noiseEffect y c)).2, by simp [hc]⟩
  simpa [← hcHat] using hanti (Finset.min'_le _ _ hj)

/-- On the event that `x ∈ C` and its realized noise effect `y ⊕ x` lies in `queriedSet zOrd q`,
the abandoned decoder `grandDecodePrefix` outputs the exact same decision as `fullGrandDecode`. -/
theorem grandDecodePrefix_eq_fullGrandDecode_of_mem {n : ℕ} {y x : Fin n → ZMod 2}
    {C : Finset (Fin n → ZMod 2)} {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)} {q : ℕ}
    (hxC : x ∈ C) (hxQ : noiseEffect y x ∈ queriedSet zOrd q) :
    grandDecodePrefix y C zOrd q = fullGrandDecode y C zOrd := by
  set jx : Fin (2 ^ n) := zOrd.symm (noiseEffect y x)
  have hjx_lt : jx.1 < q := (mem_queriedSet_iff zOrd q (noiseEffect y x)).mp hxQ
  have hjx_C : noiseEffect y (zOrd jx) ∈ C := by simpa [jx] using hxC
  have hjx_q : jx ∈ hitIndices y C zOrd q := (mem_hitIndices_iff y C zOrd q jx).mpr ⟨hjx_lt, hjx_C⟩
  have hjx_f : jx ∈ hitIndices y C zOrd (2 ^ n) :=
    (mem_hitIndices_iff y C zOrd (2 ^ n) jx).mpr ⟨jx.2, hjx_C⟩
  have hne_q : (hitIndices y C zOrd q).Nonempty := ⟨jx, hjx_q⟩
  have hne_f : (hitIndices y C zOrd (2 ^ n)).Nonempty := ⟨jx, hjx_f⟩
  have hmin : (hitIndices y C zOrd q).min' hne_q = (hitIndices y C zOrd (2 ^ n)).min' hne_f := by
    refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.min'_le _ _ ?_)
    · have hm := Finset.min'_mem (hitIndices y C zOrd (2 ^ n)) hne_f
      have hle := Fin.le_iff_val_le_val.mp (Finset.min'_le _ jx hjx_f)
      exact (mem_hitIndices_iff y C zOrd q _).mpr
        ⟨lt_of_le_of_lt hle hjx_lt, ((mem_hitIndices_iff y C zOrd (2 ^ n) _).mp hm).2⟩
    · have hm := Finset.min'_mem (hitIndices y C zOrd q) hne_q
      exact (mem_hitIndices_iff y C zOrd (2 ^ n) _).mpr
        ⟨((hitIndices y C zOrd q).min' hne_q).2, ((mem_hitIndices_iff y C zOrd q _).mp hm).2⟩
  rw [fullGrandDecode_def, grandDecodePrefix_def, grandDecodePrefix_def,
    dite_eq_left hne_q, dite_eq_left hne_f, hmin]

/-- Pointwise deterministic error decomposition: any block error of the abandoned decoder either
is already a block error of full GRAND or occurs when `y ⊕ x ∉ A_q`. -/
theorem fullGrandDecode_ne_or_notMem_queriedSet_of_grandDecodePrefix_ne {n : ℕ}
    {y x : Fin n → ZMod 2} {C : Finset (Fin n → ZMod 2)}
    {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)} {q : ℕ}
    (herr : grandDecodePrefix y C zOrd q ≠ some x) :
    fullGrandDecode y C zOrd ≠ some x ∨ noiseEffect y x ∉ queriedSet zOrd q := by
  by_cases hxC : x ∈ C
  · by_cases hxQ : noiseEffect y x ∈ queriedSet zOrd q
    · exact Or.inl (grandDecodePrefix_eq_fullGrandDecode_of_mem hxC hxQ ▸ herr)
    · exact Or.inr hxQ
  · exact Or.inl fun hfull ↦ hxC (mem_of_grandDecodePrefix_eq_some hfull)

end Decoders

/-! ### Conditional noise-effect posterior, canonical ordering, and Theorem 4 -/

section PosteriorTailAbandonment

/-- Block error probability `P_e^{full}(n)` of full GRAND on `(Ω, μ)`. -/
def fullGrandBlockErrorProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (C : Ω → Finset (Fin n → ZMod 2)) (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ))
    (h : ℝ → ZMod 2) (zOrd : (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2))) : ℝ :=
  μ.real {ω | fullGrandDecode (hardDecisionVec h (R ω)) (C ω) (zOrd (R ω)) ≠ some (X ω)}

/-- Definitional unfolding of `fullGrandBlockErrorProb`. -/
lemma fullGrandBlockErrorProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (C : Ω → Finset (Fin n → ZMod 2)) (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ))
    (h : ℝ → ZMod 2) (zOrd : (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2))) :
    fullGrandBlockErrorProb μ C X R h zOrd =
      μ.real {ω | fullGrandDecode (hardDecisionVec h (R ω)) (C ω) (zOrd (R ω)) ≠ some (X ω)} := by
  rfl

/-- Block error probability `P_e^{ab}(n)` of abandoned GRAND stopping after `q_n(R(ω))` queries,
counting abandonment (`none`) as a block error. -/
def abandonedGrandBlockErrorProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (C : Ω → Finset (Fin n → ZMod 2)) (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ))
    (h : ℝ → ZMod 2) (zOrd : (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2)))
    (q_n : (Fin n → ℝ) → ℕ) : ℝ :=
  μ.real {ω |
    grandDecodePrefix (hardDecisionVec h (R ω)) (C ω) (zOrd (R ω)) (q_n (R ω)) ≠ some (X ω)}

/-- Definitional unfolding of `abandonedGrandBlockErrorProb`. -/
lemma abandonedGrandBlockErrorProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (C : Ω → Finset (Fin n → ZMod 2)) (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ))
    (h : ℝ → ZMod 2) (zOrd : (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2)))
    (q_n : (Fin n → ℝ) → ℕ) :
    abandonedGrandBlockErrorProb μ C X R h zOrd q_n = μ.real {ω |
      grandDecodePrefix (hardDecisionVec h (R ω)) (C ω) (zOrd (R ω)) (q_n (R ω)) ≠ some (X ω)} := by
  rfl

lemma fullGrandBlockErrorProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (C : Ω → Finset (Fin n → ZMod 2)) (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ))
    (h : ℝ → ZMod 2) (zOrd : (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2))) :
    0 ≤ fullGrandBlockErrorProb μ C X R h zOrd := measureReal_nonneg

lemma abandonedGrandBlockErrorProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (C : Ω → Finset (Fin n → ZMod 2)) (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ))
    (h : ℝ → ZMod 2) (zOrd : (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2)))
    (q_n : (Fin n → ℝ) → ℕ) :
    0 ≤ abandonedGrandBlockErrorProb μ C X R h zOrd q_n := measureReal_nonneg

/-- Regular conditional probability distribution `π_{r^n}(z^n) = Pr{Z^n = z^n | R^n = r^n}` of
the hard-decision noise effect `Z^n = h(R^n) ⊕ X^n` given the received vector `R^n = r^n`. -/
def condNoisePosterior {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {n : ℕ} (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ)) (h : ℝ → ZMod 2)
    (r : Fin n → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  (ProbabilityTheory.condDistrib
    (fun ω ↦ noiseEffect (hardDecisionVec h (R ω)) (X ω)) R μ r).real {z}

/-- Definitional unfolding of `condNoisePosterior`. -/
lemma condNoisePosterior_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {n : ℕ} (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ)) (h : ℝ → ZMod 2)
    (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    condNoisePosterior μ X R h r z = (ProbabilityTheory.condDistrib
      (fun ω ↦ noiseEffect (hardDecisionVec h (R ω)) (X ω)) R μ r).real {z} := by rfl

lemma condNoisePosterior_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {n : ℕ} (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ)) (h : ℝ → ZMod 2)
    (r : Fin n → ℝ) (z : Fin n → ZMod 2) : 0 ≤ condNoisePosterior μ X R h r z :=
  measureReal_nonneg

/-- For every `r`, `condNoisePosterior μ X R h r` sums to `1` over `{0, 1}^n`. -/
theorem sum_condNoisePosterior_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {n : ℕ} (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ))
    (h : ℝ → ZMod 2) (r : Fin n → ℝ) :
    ∑ z : Fin n → ZMod 2, condNoisePosterior μ X R h r z = 1 := by
  simp only [condNoisePosterior_def]; rw [sum_measureReal_singleton, coe_univ, probReal_univ]

/-- Measurability of `r ↦ condNoisePosterior μ X R h r z` for each fixed noise pattern `z`. -/
lemma measurable_condNoisePosterior {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {n : ℕ} (X : Ω → (Fin n → ZMod 2)) (R : Ω → (Fin n → ℝ))
    (h : ℝ → ZMod 2) (z : Fin n → ZMod 2) :
    Measurable (fun r ↦ condNoisePosterior μ X R h r z) := by
  simp only [condNoisePosterior_def, Measure.real]
  exact (Kernel.measurable_coe _ (measurableSet_singleton z)).ennreal_toReal

/-- Fixed reference bijection `Fin (2 ^ n) ≃ (Fin n → ZMod 2)` used for deterministic
tie-breaking in `canonicalPosteriorOrder`. -/
def baseWordEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → ZMod 2) = 2 ^ n)).symm

/-- Canonical deterministic enumeration of `{0, 1}^n` in nonincreasing order of `pi`, breaking
ties deterministically via `Tuple.sortDesc` along `baseWordEquiv`. -/
def canonicalPosteriorOrder {n : ℕ} (pi : (Fin n → ZMod 2) → ℝ) :
    Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  (Tuple.sortDesc (pi ∘ baseWordEquiv n)).trans (baseWordEquiv n)

/-- Definitional unfolding of `canonicalPosteriorOrder`. -/
lemma canonicalPosteriorOrder_def {n : ℕ} (pi : (Fin n → ZMod 2) → ℝ) :
    canonicalPosteriorOrder pi =
      (Tuple.sortDesc (pi ∘ baseWordEquiv n)).trans (baseWordEquiv n) := by rfl

/-- `canonicalPosteriorOrder pi` orders `{0, 1}^n` in nonincreasing `pi`-order. -/
theorem antitone_canonicalPosteriorOrder {n : ℕ} (pi : (Fin n → ZMod 2) → ℝ) :
    Antitone (pi ∘ canonicalPosteriorOrder pi) :=
  Tuple.antitone_sortDesc (pi ∘ baseWordEquiv n)

private lemma measurable_sortDesc {α : Type*} [MeasurableSpace α] {m : ℕ} {f : α → Fin m → ℝ}
    (hf : ∀ i, Measurable (fun a ↦ f a i)) :
    Measurable (fun a (j : Fin m) ↦ Tuple.sortDesc (f a) j) := by
  refine Measurable.of_eval fun j ↦ measurable_to_countable' fun k ↦ ?_
  have hperm (σ : Equiv.Perm (Fin m)) : MeasurableSet {a : α | Tuple.sortDesc (f a) = σ} := by
    have heq : {a : α | Tuple.sortDesc (f a) = σ} =
        (⋂ (i : Fin m) (l : Fin m),
          if i ≤ l then {a : α | f a (σ l) ≤ f a (σ i)} else Set.univ) ∩
        (⋂ (i : Fin m) (l : Fin m),
          {a : α | f a i = f a l}ᶜ ∪ {a : α | σ⁻¹ i ≤ σ⁻¹ l → i ≤ l}) := by
      ext a; simp only [Set.mem_ofPred_eq, eq_comm (a := Tuple.sortDesc (f a)),
        Tuple.eq_sortDesc_iff, Antitone, Function.comp_apply, Tuple.isStable_iff_imp,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      exact and_congr (forall₂_congr fun i l ↦ by by_cases hil : i ≤ l <;> simp [hil])
        (forall₂_congr fun _ _ ↦ by tauto)
    rw [heq]
    refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦ ?_).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
        (measurableSet_eq_fun (hf i) (hf l)).compl.union (MeasurableSet.const _))
    split_ifs <;> [exact measurableSet_le (hf (σ l)) (hf (σ i)); exact MeasurableSet.univ]
  have hpre : (fun a ↦ Tuple.sortDesc (f a) j) ⁻¹' {k} =
      ⋃ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ σ j = k),
        {a : α | Tuple.sortDesc (f a) = σ} := by ext a; simp
  exact hpre ▸ Finset.measurableSet_biUnion _ fun σ _ ↦ hperm σ

/-- Measurability of `r ↦ canonicalPosteriorOrder (pi r)` whenever each coordinate weight
`r ↦ pi r z` is measurable. -/
theorem measurable_canonicalPosteriorOrder {α : Type*} [MeasurableSpace α] {n : ℕ}
    {pi : α → (Fin n → ZMod 2) → ℝ} (hpi : ∀ z, Measurable (fun a ↦ pi a z)) :
    Measurable (fun a (j : Fin (2 ^ n)) ↦ canonicalPosteriorOrder (pi a) j) := by
  have hsort := measurable_sortDesc (f := fun a i ↦ pi a (baseWordEquiv n i))
    (fun i ↦ hpi (baseWordEquiv n i))
  exact Measurable.of_eval fun j ↦
    (measurable_of_finite (baseWordEquiv n)).comp ((measurable_pi_apply j).comp hsort)

private lemma measurable_noiseEffect_rv {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Ω → (Fin n → ZMod 2)} {R : Ω → (Fin n → ℝ)} {h : ℝ → ZMod 2}
    (hX : Measurable X) (hR : Measurable R) (hh : Measurable h) :
    Measurable (fun ω ↦ noiseEffect (hardDecisionVec h (R ω)) (X ω)) := by
  have hy : Measurable (fun ω ↦ hardDecisionVec h (R ω)) :=
    Measurable.of_eval fun i ↦ by
      simp only [hardDecisionVec_apply]; exact hh.comp ((measurable_pi_apply i).comp hR)
  exact Measurable.of_eval fun i ↦ by
    simp only [noiseEffect_apply]
    exact (measurable_of_finite fun p : ZMod 2 × ZMod 2 ↦ p.1 + p.2).comp
      (((measurable_pi_apply i).comp hy).prodMk ((measurable_pi_apply i).comp hX))

private lemma measureReal_union_le_of_isFiniteMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B : Set Ω) :
    μ.real (A ∪ B) ≤ μ.real A + μ.real B := by
  simp only [Measure.real]
  have htop : μ A + μ B ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨measure_lt_top μ A, measure_lt_top μ B⟩).ne
  exact (ENNReal.toReal_mono htop (measure_union_le A B)).trans_eq
    (ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B))

private lemma measurableSet_notMem_queriedSet_prod {n : ℕ}
    {zOrd : (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2))} {q_n : (Fin n → ℝ) → ℕ}
    (hzOrd : Measurable (fun r (j : Fin (2 ^ n)) ↦ zOrd r j)) (hq_n : Measurable q_n) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → ZMod 2) | p.2 ∉ queriedSet (zOrd p.1) (q_n p.1)} := by
  set S : Set ((Fin n → ℝ) × (Fin n → ZMod 2)) := {p | p.2 ∉ queriedSet (zOrd p.1) (q_n p.1)}
  have hcompl : Sᶜ = ⋃ j : Fin (2 ^ n),
      {p : (Fin n → ℝ) × (Fin n → ZMod 2) | j.1 < q_n p.1} ∩
        {p : (Fin n → ℝ) × (Fin n → ZMod 2) | zOrd p.1 j = p.2} := by
    ext ⟨r, z⟩; simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, mem_queriedSet_iff,
      Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hlt ↦ ⟨(zOrd r).symm z, hlt, by simp⟩,
      fun ⟨j, hjq, hrz⟩ ↦ by simpa [← hrz] using hjq⟩
  rw [← compl_compl S, hcompl]
  exact (MeasurableSet.iUnion fun j ↦ ((hq_n.comp measurable_fst) measurableSet_Ioi).inter
    (measurableSet_eq_fun (((measurable_pi_apply j).comp hzOrd).comp measurable_fst)
      measurable_snd)).compl

private lemma condDistrib_notMem_queriedSet_eq_ambientTailMass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {n : ℕ} (X : Ω → (Fin n → ZMod 2))
    (R : Ω → (Fin n → ℝ)) (h : ℝ → ZMod 2)
    (zOrd : (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2))) (q_n : (Fin n → ℝ) → ℕ)
    (r : Fin n → ℝ) :
    (ProbabilityTheory.condDistrib
      (fun ω ↦ noiseEffect (hardDecisionVec h (R ω)) (X ω)) R μ r).real
        {z | z ∉ queriedSet (zOrd r) (q_n r)} =
      ambientTailMass (zOrd r) (q_n r) (condNoisePosterior μ X R h r) := by
  have hset : {z : Fin n → ZMod 2 | z ∉ queriedSet (zOrd r) (q_n r)} =
      ((Finset.univ \ queriedSet (zOrd r) (q_n r) : Finset (Fin n → ZMod 2)) :
        Set (Fin n → ZMod 2)) := by ext z; simp
  rw [hset, ambientTailMass_def, ← sum_measureReal_singleton]; rfl

private lemma measurable_ambientTailMass_condNoisePosterior {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {n : ℕ} (X : Ω → (Fin n → ZMod 2))
    (R : Ω → (Fin n → ℝ)) (h : ℝ → ZMod 2)
    {zOrd : (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2))} {q_n : (Fin n → ℝ) → ℕ}
    (hzOrd : Measurable (fun r (j : Fin (2 ^ n)) ↦ zOrd r j)) (hq_n : Measurable q_n) :
    Measurable (fun r ↦ ambientTailMass (zOrd r) (q_n r) (condNoisePosterior μ X R h r)) := by
  have heq : (fun r ↦ ambientTailMass (zOrd r) (q_n r) (condNoisePosterior μ X R h r)) =
      fun r ↦ (ProbabilityTheory.condDistrib
        (fun ω ↦ noiseEffect (hardDecisionVec h (R ω)) (X ω)) R μ r
        (Prod.mk r ⁻¹' {p | p.2 ∉ queriedSet (zOrd p.1) (q_n p.1)})).toReal :=
    funext fun r ↦ (condDistrib_notMem_queriedSet_eq_ambientTailMass μ X R h zOrd q_n r).symm
  rw [heq]
  exact (Kernel.measurable_kernel_prodMk_left
    (measurableSet_notMem_queriedSet_prod hzOrd hq_n)).ennreal_toReal

/-- Ambient-tail abandonment bound for a shared measurable query order: the miss probability
`Pr{Z^n ∉ A_{q_n(R^n)}(R^n)}` equals `E[T_{q_n(R^n)}(R^n)]`, and `(μ.map R)`-a.e. tail bound
`T_{q_n(r^n)}(r^n) ≤ ε` implies `P_e^{ab}(n) ≤ P_e^{full}(n) + ε`. -/
theorem posterior_tail_abandonment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (C : Ω → Finset (Fin n → ZMod 2))
    {X : Ω → (Fin n → ZMod 2)} {R : Ω → (Fin n → ℝ)} {h : ℝ → ZMod 2}
    {zOrd : (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2))} {q_n : (Fin n → ℝ) → ℕ} {ε : ℝ}
    (hX : Measurable X) (hR : Measurable R) (hh : Measurable h)
    (hzOrd : Measurable (fun r (j : Fin (2 ^ n)) ↦ zOrd r j)) (hq_n : Measurable q_n)
    (hε : ∀ᵐ r ∂(μ.map R),
      ambientTailMass (zOrd r) (q_n r) (condNoisePosterior μ X R h r) ≤ ε) :
    μ.real {ω |
        noiseEffect (hardDecisionVec h (R ω)) (X ω) ∉ queriedSet (zOrd (R ω)) (q_n (R ω))} =
      (∫ r, ambientTailMass (zOrd r) (q_n r) (condNoisePosterior μ X R h r) ∂(μ.map R)) ∧
    abandonedGrandBlockErrorProb μ C X R h zOrd q_n ≤
      fullGrandBlockErrorProb μ C X R h zOrd + ε := by
  set Z : Ω → (Fin n → ZMod 2) := fun ω ↦ noiseEffect (hardDecisionVec h (R ω)) (X ω)
  have hZ : Measurable Z := measurable_noiseEffect_rv hX hR hh
  let S : Set ((Fin n → ℝ) × (Fin n → ZMod 2)) := {p | p.2 ∉ queriedSet (zOrd p.1) (q_n p.1)}
  have hS_meas : MeasurableSet S := measurableSet_notMem_queriedSet_prod hzOrd hq_n
  have hdisint : μ.real {ω | Z ω ∉ queriedSet (zOrd (R ω)) (q_n (R ω))} =
      ∫ r, ambientTailMass (zOrd r) (q_n r) (condNoisePosterior μ X R h r) ∂(μ.map R) := by
    have hmap : μ ((fun ω ↦ (R ω, Z ω)) ⁻¹' S) =
        ∫⁻ r, ProbabilityTheory.condDistrib Z R μ r (Prod.mk r ⁻¹' S) ∂(μ.map R) := by
      rw [← Measure.map_apply (hR.prodMk hZ) hS_meas,
        ← ProbabilityTheory.compProd_map_condDistrib hR.aemeasurable hZ.aemeasurable,
        Measure.compProd_apply hS_meas]
    change (μ ((fun ω ↦ (R ω, Z ω)) ⁻¹' S)).toReal = _
    rw [hmap, ← integral_toReal (Kernel.measurable_kernel_prodMk_left hS_meas).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
    exact integral_congr_ae (Eventually.of_forall
      (condDistrib_notMem_queriedSet_eq_ambientTailMass μ X R h zOrd q_n))
  refine ⟨hdisint, ?_⟩
  have hint_tail : Integrable
      (fun r ↦ ambientTailMass (zOrd r) (q_n r) (condNoisePosterior μ X R h r)) (μ.map R) := by
    refine Integrable.of_bound
      (measurable_ambientTailMass_condNoisePosterior μ X R h hzOrd hq_n).aestronglyMeasurable 1
      (Eventually.of_forall fun r ↦ ?_)
    have hnn := ambientTailMass_nonneg (zOrd r) (q_n r) (condNoisePosterior_nonneg μ X R h r)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn,
      ambientTailMass_eq_one_sub (zOrd r) (q_n r) (sum_condNoisePosterior_eq_one μ X R h r)]
    linarith [Finset.sum_nonneg fun (j : Fin (2 ^ n)) (_ : j ∈ Finset.univ.filter (·.1 < q_n r)) ↦
      condNoisePosterior_nonneg μ X R h r (zOrd r j)]
  have hexp_le :
      (∫ r, ambientTailMass (zOrd r) (q_n r) (condNoisePosterior μ X R h r) ∂(μ.map R)) ≤ ε :=
    (integral_mono_ae hint_tail (integrable_const ε) hε).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hsub : {ω | grandDecodePrefix (hardDecisionVec h (R ω)) (C ω) (zOrd (R ω)) (q_n (R ω)) ≠
        some (X ω)} ⊆
      {ω | fullGrandDecode (hardDecisionVec h (R ω)) (C ω) (zOrd (R ω)) ≠ some (X ω)} ∪
        {ω | Z ω ∉ queriedSet (zOrd (R ω)) (q_n (R ω))} :=
    fun _ hω ↦ fullGrandDecode_ne_or_notMem_queriedSet_of_grandDecodePrefix_ne hω
  rw [abandonedGrandBlockErrorProb_def, fullGrandBlockErrorProb_def]
  exact (measureReal_mono hsub).trans ((measureReal_union_le_of_isFiniteMeasure μ _ _).trans
    (by linarith [hdisint, hexp_le]))

/-- Ambient-tail abandonment bound specialized to `canonicalPosteriorOrder`: full GRAND and
abandoned GRAND query `{0, 1}^n` in nonincreasing `condNoisePosterior` order, and `(μ.map R)`-a.e.
tail bound `T_{q_n(r^n)}(r^n) ≤ ε` implies `P_e^{ab}(n) ≤ P_e^{full}(n) + ε`. -/
theorem posterior_tail_abandonment_canonicalOrder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (C : Ω → Finset (Fin n → ZMod 2))
    {X : Ω → (Fin n → ZMod 2)} {R : Ω → (Fin n → ℝ)} {h : ℝ → ZMod 2}
    {q_n : (Fin n → ℝ) → ℕ} {ε : ℝ}
    (hX : Measurable X) (hR : Measurable R) (hh : Measurable h) (hq_n : Measurable q_n)
    (hε : ∀ᵐ r ∂(μ.map R),
      ambientTailMass (canonicalPosteriorOrder (condNoisePosterior μ X R h r)) (q_n r)
        (condNoisePosterior μ X R h r) ≤ ε) :
    (∀ r, Antitone (condNoisePosterior μ X R h r ∘
        canonicalPosteriorOrder (condNoisePosterior μ X R h r))) ∧
    abandonedGrandBlockErrorProb μ C X R h
        (fun r ↦ canonicalPosteriorOrder (condNoisePosterior μ X R h r)) q_n ≤
      fullGrandBlockErrorProb μ C X R h
        (fun r ↦ canonicalPosteriorOrder (condNoisePosterior μ X R h r)) + ε :=
  ⟨fun _ ↦ antitone_canonicalPosteriorOrder _,
    (posterior_tail_abandonment μ C hX hR hh
      (measurable_canonicalPosteriorOrder (measurable_condNoisePosterior μ X R h)) hq_n hε).2⟩

/-- Vanishing-error transfer: if `P_e^{full}(n) → 0` and `ε_n → 0` under the a.e. ambient-tail
bound `T_{q_n(r^n)}(r^n) ≤ ε_n`, then `P_e^{ab}(n) → 0`. -/
theorem tendsto_abandonedGrandBlockErrorProb_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (C : ∀ n, Ω n → Finset (Fin n → ZMod 2))
    {X : ∀ n, Ω n → (Fin n → ZMod 2)} {R : ∀ n, Ω n → (Fin n → ℝ)} {h : ℕ → ℝ → ZMod 2}
    {zOrd : ∀ n, (Fin n → ℝ) → (Fin (2 ^ n) ≃ (Fin n → ZMod 2))}
    {q_n : ∀ n, (Fin n → ℝ) → ℕ} {ε : ℕ → ℝ}
    (hX : ∀ n, Measurable (X n)) (hR : ∀ n, Measurable (R n)) (hh : ∀ n, Measurable (h n))
    (hzOrd : ∀ n, Measurable (fun r (j : Fin (2 ^ n)) ↦ zOrd n r j))
    (hq_n : ∀ n, Measurable (q_n n))
    (hε : ∀ n, ∀ᵐ r ∂((μ n).map (R n)),
      ambientTailMass (zOrd n r) (q_n n r) (condNoisePosterior (μ n) (X n) (R n) (h n) r) ≤ ε n)
    (hfull : Tendsto (fun n ↦ fullGrandBlockErrorProb (μ n) (C n) (X n) (R n) (h n) (zOrd n))
      atTop (𝓝 0))
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ abandonedGrandBlockErrorProb (μ n) (C n) (X n) (R n) (h n) (zOrd n) (q_n n))
      atTop (𝓝 0) :=
  squeeze_zero
    (fun n ↦ abandonedGrandBlockErrorProb_nonneg (μ n) (C n) (X n) (R n) (h n) (zOrd n) (q_n n))
    (fun n ↦ (posterior_tail_abandonment (μ n) (C n) (hX n) (hR n) (hh n) (hzOrd n) (hq_n n)
      (hε n)).2)
    (by simpa using hfull.add hε0)

end PosteriorTailAbandonment

/-! ### Stationary-ergodic binary noise entropy rate and Shannon–McMillan–Breiman tail limit -/

section StationaryErgodicNoise

/-- Length-`n` binary noise block `(Z_0(ω), Z_0(T ω), ..., Z_0(T^{n-1} ω))` generated by a
transformation `T : Ω_Z → Ω_Z` and binary observable `Z₀ : Ω_Z → ZMod 2`. -/
def noiseBlock {Ω_Z : Type*} (T : Ω_Z → Ω_Z) (Z₀ : Ω_Z → ZMod 2) (n : ℕ) (ω : Ω_Z) :
    Fin n → ZMod 2 :=
  fun i ↦ Z₀ (T^[i.1] ω)

/-- Definitional unfolding of `noiseBlock`. -/
lemma noiseBlock_def {Ω_Z : Type*} (T : Ω_Z → Ω_Z) (Z₀ : Ω_Z → ZMod 2) (n : ℕ) (ω : Ω_Z) :
    noiseBlock T Z₀ n ω = fun i ↦ Z₀ (T^[i.1] ω) := by rfl

@[simp]
lemma noiseBlock_apply {Ω_Z : Type*} (T : Ω_Z → Ω_Z) (Z₀ : Ω_Z → ZMod 2) (n : ℕ) (ω : Ω_Z)
    (i : Fin n) :
    noiseBlock T Z₀ n ω i = Z₀ (T^[i.1] ω) := by rfl

/-- Exact length-`n` binary noise block PMF `P_{Z^n}(z^n) = μ_Z.real {ω | noiseBlock ... ω = z}`. -/
def noiseBlockProb {Ω_Z : Type*} [MeasurableSpace Ω_Z] (μ_Z : Measure Ω_Z) (T : Ω_Z → Ω_Z)
    (Z₀ : Ω_Z → ZMod 2) (n : ℕ) (z : Fin n → ZMod 2) : ℝ :=
  μ_Z.real {ω | noiseBlock T Z₀ n ω = z}

/-- Definitional unfolding of `noiseBlockProb`. -/
lemma noiseBlockProb_def {Ω_Z : Type*} [MeasurableSpace Ω_Z] (μ_Z : Measure Ω_Z) (T : Ω_Z → Ω_Z)
    (Z₀ : Ω_Z → ZMod 2) (n : ℕ) (z : Fin n → ZMod 2) :
    noiseBlockProb μ_Z T Z₀ n z = μ_Z.real {ω | noiseBlock T Z₀ n ω = z} := by rfl

lemma measurable_noiseBlock {Ω_Z : Type*} [MeasurableSpace Ω_Z] {T : Ω_Z → Ω_Z}
    {Z₀ : Ω_Z → ZMod 2} (hT : Measurable T) (hZ₀ : Measurable Z₀) (n : ℕ) :
    Measurable (noiseBlock T Z₀ n) :=
  Measurable.of_eval fun i ↦ hZ₀.comp (hT.iterate i.1)

lemma noiseBlockProb_nonneg {Ω_Z : Type*} [MeasurableSpace Ω_Z] (μ_Z : Measure Ω_Z)
    (T : Ω_Z → Ω_Z) (Z₀ : Ω_Z → ZMod 2) (n : ℕ) (z : Fin n → ZMod 2) :
    0 ≤ noiseBlockProb μ_Z T Z₀ n z := measureReal_nonneg

/-- The length-`n` binary noise block probabilities `noiseBlockProb` sum to `1` over `{0, 1}^n`. -/
theorem sum_noiseBlockProb_eq_one {Ω_Z : Type*} [MeasurableSpace Ω_Z] (μ_Z : Measure Ω_Z)
    [IsProbabilityMeasure μ_Z] {T : Ω_Z → Ω_Z} {Z₀ : Ω_Z → ZMod 2}
    (hT : Measurable T) (hZ₀ : Measurable Z₀) (n : ℕ) :
    ∑ z : Fin n → ZMod 2, noiseBlockProb μ_Z T Z₀ n z = 1 := by
  have hm := measurable_noiseBlock hT hZ₀ n
  have heq (z : Fin n → ZMod 2) :
      noiseBlockProb μ_Z T Z₀ n z = (μ_Z.map (noiseBlock T Z₀ n)).real {z} := by
    rw [noiseBlockProb_def, Measure.real, Measure.real,
      Measure.map_apply hm (measurableSet_singleton z)]; rfl
  simp_rw [heq]; rw [sum_measureReal_singleton, coe_univ, probReal_univ]

/-- Finite measurable partition of `Ω_Z` into the nonempty fibers of `Z₀ : Ω_Z → ZMod 2`. -/
def binaryNoisePartition {Ω_Z : Type*} (Z₀ : Ω_Z → ZMod 2) : Finpartition (Set.univ : Set Ω_Z) :=
  Finpartition.ofFibers Z₀

/-- Definitional unfolding of `binaryNoisePartition`. -/
lemma binaryNoisePartition_def {Ω_Z : Type*} (Z₀ : Ω_Z → ZMod 2) :
    binaryNoisePartition Z₀ = Finpartition.ofFibers Z₀ := by rfl

/-- Entropy rate `H(Z)` of the binary noise process in bits per channel use, defined via
Kolmogorov–Sinai dynamical partition entropy normalized by `Real.log 2`. -/
def binaryEntropyRateBits {Ω_Z : Type*} [MeasurableSpace Ω_Z] (T : Ω_Z → Ω_Z)
    (μ_Z : Measure Ω_Z) (Z₀ : Ω_Z → ZMod 2) : ℝ :=
  MeasureTheory.dynamicalPartitionEntropy T μ_Z (binaryNoisePartition Z₀) / Real.log 2

/-- Definitional unfolding of `binaryEntropyRateBits`. -/
lemma binaryEntropyRateBits_def {Ω_Z : Type*} [MeasurableSpace Ω_Z] (T : Ω_Z → Ω_Z)
    (μ_Z : Measure Ω_Z) (Z₀ : Ω_Z → ZMod 2) :
    binaryEntropyRateBits T μ_Z Z₀ =
      MeasureTheory.dynamicalPartitionEntropy T μ_Z (binaryNoisePartition Z₀) / Real.log 2 := by
  rfl

lemma binaryEntropyRateBits_nonneg {Ω_Z : Type*} [MeasurableSpace Ω_Z] (T : Ω_Z → Ω_Z)
    (μ_Z : Measure Ω_Z) [IsProbabilityMeasure μ_Z] (Z₀ : Ω_Z → ZMod 2) :
    0 ≤ binaryEntropyRateBits T μ_Z Z₀ :=
  div_nonneg (MeasureTheory.dynamicalPartitionEntropy_nonneg T (binaryNoisePartition Z₀))
    (Real.log_pos one_lt_two).le

lemma binaryEntropyRateBits_le_one {Ω_Z : Type*} [MeasurableSpace Ω_Z] {T : Ω_Z → Ω_Z}
    {μ_Z : Measure Ω_Z} [IsProbabilityMeasure μ_Z] (hT : MeasurePreserving T μ_Z μ_Z)
    {Z₀ : Ω_Z → ZMod 2} (hZ₀ : Measurable Z₀) :
    binaryEntropyRateBits T μ_Z Z₀ ≤ 1 := by
  rw [binaryEntropyRateBits_def, div_le_one (Real.log_pos one_lt_two)]
  have hP : ∀ A ∈ (binaryNoisePartition Z₀).parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_ofFibers hZ₀ hA
  have hcard : (binaryNoisePartition Z₀).parts.card ≤ 2 := by
    refine (Finset.card_le_card (t := (Finset.univ : Finset (ZMod 2)).image (Z₀ ⁻¹' {·})) ?_).trans
      (Finset.card_image_le.trans (by simp))
    intro A hA
    obtain ⟨ω, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
    exact Finset.mem_image.mpr ⟨Z₀ ω, Finset.mem_univ _, rfl⟩
  rcases eq_or_lt_of_le (Nat.zero_le (binaryNoisePartition Z₀).parts.card) with h0 | hpos
  · have hp0 : MeasureTheory.partitionEntropy μ_Z (binaryNoisePartition Z₀) = 0 := by
      rw [MeasureTheory.partitionEntropy_def, Finset.card_eq_zero.mp h0.symm, Finset.sum_empty]
    exact (hT.dynamicalPartitionEntropy_le_partitionEntropy hP).trans
      (hp0.le.trans (Real.log_pos one_lt_two).le)
  · exact (hT.dynamicalPartitionEntropy_le_partitionEntropy hP).trans
      ((MeasureTheory.partitionEntropy_le_log_card hP).trans
        (Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hcard)))

private lemma preimage_ofFibers_local {X Y κ : Type*} [Finite κ] (g : Y → κ) (f : X → Y) :
    (Finpartition.ofFibers g).preimage f = Finpartition.ofFibers (g ∘ f) := by
  ext B; simp only [Finpartition.mem_parts_preimage_iff, Finpartition.mem_ofFibers_parts, comp]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.nonempty_iff_ne_empty.mp ⟨x, h ▸ rfl⟩, _, ⟨f x, rfl⟩, h ▸ rfl⟩⟩
  rintro ⟨hB, -, ⟨y, rfl⟩, rfl⟩; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hB
  exact ⟨x, by ext z; simp [show g (f x) = g y by simpa using hx]⟩

private lemma dynamicalRefinement_binaryNoisePartition {Ω_Z : Type*} [Nonempty Ω_Z]
    (T : Ω_Z → Ω_Z) (Z₀ : Ω_Z → ZMod 2) (n : ℕ) :
    (binaryNoisePartition Z₀).dynamicalRefinement T n =
      Finpartition.ofFibers (noiseBlock T Z₀ n) := by
  rw [binaryNoisePartition_def]
  induction n with
  | zero =>
    have huniv : (Set.univ : Set Ω_Z) ≠ ⊥ :=
      Set.nonempty_iff_ne_empty.mp ⟨Classical.arbitrary Ω_Z, Set.mem_univ _⟩
    ext B; rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top huniv,
      mem_singleton, Finpartition.mem_ofFibers_parts]
    have h0 (ω₁ ω₂ : Ω_Z) : noiseBlock T Z₀ 0 ω₁ = noiseBlock T Z₀ 0 ω₂ := funext fun i ↦ i.elim0
    exact ⟨fun h ↦ h ▸ ⟨Classical.arbitrary Ω_Z,
        Set.eq_univ_of_forall fun ω ↦ h0 ω (Classical.arbitrary Ω_Z)⟩,
      fun ⟨ω₀, h⟩ ↦ h.symm.trans (Set.eq_univ_of_forall fun ω ↦ h0 ω ω₀)⟩
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, preimage_ofFibers_local]
    have hfib (x : Ω_Z) :
        Z₀ ⁻¹' {Z₀ x} ∩ (noiseBlock T Z₀ n ∘ T) ⁻¹' {noiseBlock T Z₀ n (T x)} =
          noiseBlock T Z₀ (n + 1) ⁻¹' {noiseBlock T Z₀ (n + 1) x} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, comp_apply]
      exact ⟨fun ⟨h0, ht⟩ ↦ funext fun i ↦ Fin.cases (by simpa using h0)
          (fun j ↦ by simpa [Function.iterate_succ_apply] using congrFun ht j) i,
        fun hz ↦ ⟨by simpa using congrFun hz 0,
          funext fun j ↦ by simpa [Function.iterate_succ_apply] using congrFun hz j.succ⟩⟩
    ext C; simp only [Finpartition.parts_inf, mem_erase, Set.bot_eq_empty, Finset.mem_image,
      mem_product, Prod.exists, Finpartition.mem_ofFibers_parts, comp_apply]
    refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨Set.nonempty_iff_ne_empty.mp ⟨x, hx ▸ rfl⟩, _, _,
      ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, (hfib x).trans hx⟩⟩
    rintro ⟨hC, -, -, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := Set.nonempty_iff_ne_empty.mpr hC
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx₁
    rw [Set.mem_preimage, comp_apply, Set.mem_singleton_iff] at hx₂
    exact ⟨x, by rw [← hx₁, ← hx₂]; exact (hfib x).symm⟩

private lemma partitionEntropy_ofFibers_local {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) (g : X → κ) :
    MeasureTheory.partitionEntropy μ (Finpartition.ofFibers g) =
      ∑ w : κ, Real.negMulLog (μ.real (g ⁻¹' {w})) := by
  classical
  have hparts : (Finpartition.ofFibers g).parts =
      (Finset.univ.filter fun w : κ ↦ g ⁻¹' {w} ≠ ∅).image (fun w ↦ g ⁻¹' {w}) := by
    ext B; simp only [Finpartition.mem_ofFibers_parts, Finset.mem_image, mem_filter, mem_univ,
      true_and]
    refine ⟨fun ⟨x, h⟩ ↦ ⟨g x, Set.nonempty_iff_ne_empty.mp ⟨x, rfl⟩, h⟩, ?_⟩
    rintro ⟨w, hne, rfl⟩; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact ⟨x, by rw [Set.mem_preimage.mp hx]⟩
  have hinj : Set.InjOn (fun w : κ ↦ g ⁻¹' {w}) ↑(Finset.univ.filter fun w : κ ↦ g ⁻¹' {w} ≠ ∅) :=
    fun w₁ h₁ w₂ _ h12 ↦ by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp h₁).2
      have hx2 : g x = w₂ := Set.mem_singleton_iff.mp (Set.mem_preimage.mp (h12.subset hx))
      exact (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx)).symm.trans hx2
  rw [MeasureTheory.partitionEntropy_def, hparts, Finset.sum_image hinj,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : κ ↦ g ⁻¹' {w} ≠ ∅),
    Finset.sum_eq_zero (s := Finset.univ.filter fun w : κ ↦ ¬g ⁻¹' {w} ≠ ∅) fun w hw ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp hw).2]; simp,
    add_zero]

/-- Normalized `n`-block binary Shannon entropy `(1/n) H_2(Z^n)` converges as `n → ∞` to
`binaryEntropyRateBits T μ_Z Z₀`. -/
theorem tendsto_blockShannonEntropyBits_div {Ω_Z : Type*} [MeasurableSpace Ω_Z]
    {μ_Z : Measure Ω_Z} [IsProbabilityMeasure μ_Z] {T : Ω_Z → Ω_Z}
    (hT : MeasurePreserving T μ_Z μ_Z) {Z₀ : Ω_Z → ZMod 2} (hZ₀ : Measurable Z₀) :
    Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∑ z : Fin n → ZMod 2,
        (-noiseBlockProb μ_Z T Z₀ n z * Real.logb 2 (noiseBlockProb μ_Z T Z₀ n z)))
      atTop (𝓝 (binaryEntropyRateBits T μ_Z Z₀)) := by
  have _ : Nonempty Ω_Z := nonempty_of_isProbabilityMeasure μ_Z
  have hP : ∀ A ∈ (binaryNoisePartition Z₀).parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_ofFibers hZ₀ hA
  have hlim := (hT.tendsto_partitionEntropy_div hP).div_const (Real.log 2)
  rw [← binaryEntropyRateBits_def] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [dynamicalRefinement_binaryNoisePartition, partitionEntropy_ofFibers_local]
  have hsum : (∑ z : Fin n → ZMod 2, Real.negMulLog (μ_Z.real (noiseBlock T Z₀ n ⁻¹' {z}))) =
      (Real.log 2) * ∑ z : Fin n → ZMod 2,
        (-noiseBlockProb μ_Z T Z₀ n z * Real.logb 2 (noiseBlockProb μ_Z T Z₀ n z)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    change Real.negMulLog (noiseBlockProb μ_Z T Z₀ n z) = _
    rw [Real.negMulLog, Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']
  rw [hsum]; field_simp [(Real.log_pos one_lt_two).ne']

/-- Shannon–McMillan–Breiman guesswork-threshold tail vanishing: for any stationary ergodic binary
noise process `(Ω_Z, μ_Z, T, Z₀)` and any slack `δ > 0`, querying the top
`min (2^n) ⌊2^{n(H(Z) + δ)}⌋₊` noise patterns in `canonicalPosteriorOrder` drives `ambientTailMass`
to `0` as `n → ∞`. -/
theorem tendsto_ambientTailMass_stationaryErgodic_zero {Ω_Z : Type*} [MeasurableSpace Ω_Z]
    {μ_Z : Measure Ω_Z} [IsProbabilityMeasure μ_Z] {T : Ω_Z → Ω_Z} (hT : Ergodic T μ_Z)
    {Z₀ : Ω_Z → ZMod 2} (hZ₀ : Measurable Z₀) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      ambientTailMass (canonicalPosteriorOrder (noiseBlockProb μ_Z T Z₀ n))
        (min (2 ^ n) ⌊(2 : ℝ) ^ ((n : ℝ) * (binaryEntropyRateBits T μ_Z Z₀ + δ))⌋₊)
        (noiseBlockProb μ_Z T Z₀ n)) atTop (𝓝 0) := by
  have _ : Nonempty Ω_Z := nonempty_of_isProbabilityMeasure μ_Z
  set H := binaryEntropyRateBits T μ_Z Z₀
  have hP : ∀ A ∈ (binaryNoisePartition Z₀).parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_ofFibers hZ₀ hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let errFun (k : ℕ) (ω : Ω_Z) : ℝ :=
    |(1 / (k : ℝ)) * MeasureTheory.infoFun μ_Z ((binaryNoisePartition Z₀).dynamicalRefinement T k) ω
      - MeasureTheory.dynamicalPartitionEntropy T μ_Z (binaryNoisePartition Z₀)|
  have hu0 : Tendsto (fun n ↦ (1 / (δ * Real.log 2)) * ∫ ω, errFun n ω ∂μ_Z) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (hT.tendsto_integral_abs_infoFun_dynamicalRefinement_div hP).const_mul (1 / (δ * Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu0
    (Eventually.of_forall fun n ↦ ambientTailMass_nonneg _ _ (noiseBlockProb_nonneg μ_Z T Z₀ n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  set pi := noiseBlockProb μ_Z T Z₀ n
  set zOrd := canonicalPosteriorOrder pi
  set q := min (2 ^ n) ⌊(2 : ℝ) ^ ((n : ℝ) * (H + δ))⌋₊
  let high : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun z ↦ (2 : ℝ) ^ (-(n : ℝ) * (H + δ)) < pi z
  have hcard_high : high.card ≤ q := by
    refine le_min (Finset.card_le_univ high |>.trans_eq (by simp)) (Nat.le_floor ?_)
    have hmul : (high.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (H + δ)) ≤ 1 := by
      calc (high.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (H + δ))
          = ∑ _z ∈ high, (2 : ℝ) ^ (-(n : ℝ) * (H + δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ high, pi z := Finset.sum_le_sum fun z hz ↦ (Finset.mem_filter.mp hz).2.le
        _ ≤ ∑ z : Fin n → ZMod 2, pi z :=
            Finset.sum_le_univ_sum_of_nonneg (noiseBlockProb_nonneg μ_Z T Z₀ n)
        _ = 1 := sum_noiseBlockProb_eq_one μ_Z hT.measurable hZ₀ n
    have hprod := mul_le_mul_of_nonneg_right hmul
      (Real.rpow_pos_of_pos two_pos ((n : ℝ) * (H + δ))).le
    rwa [mul_assoc, ← Real.rpow_add two_pos, neg_mul, neg_add_cancel, Real.rpow_zero, mul_one,
      one_mul] at hprod
  have hhigh_sub : high ⊆ queriedSet zOrd q := by
    intro z hz; by_contra hz_not
    have hq_le_idx : q ≤ (zOrd.symm z).1 := not_lt.mp ((mem_queriedSet_iff zOrd q z).not.mp hz_not)
    have hq_sub : queriedSet zOrd q ⊆ high := fun w hw ↦ by
      have hw_lt := lt_of_lt_of_le ((mem_queriedSet_iff zOrd q w).mp hw) hq_le_idx
      have hpi_le : pi z ≤ pi w := by
        simpa [zOrd] using antitone_canonicalPosteriorOrder pi (Fin.le_iff_val_le_val.mpr hw_lt.le)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        lt_of_lt_of_le (Finset.mem_filter.mp hz).2 hpi_le⟩
    have hcard_ins := Finset.card_le_card (Finset.insert_subset hz hq_sub)
    rw [Finset.card_insert_of_notMem hz_not, card_queriedSet_of_le zOrd (min_le_left _ _)]
      at hcard_ins
    omega
  set lowPos := (Finset.univ \ high).filter (fun z ↦ 0 < pi z)
  let B : Set Ω_Z := ⋃ z ∈ lowPos, noiseBlock T Z₀ n ⁻¹' {z}
  have hB_meas : MeasurableSet B := lowPos.measurableSet_biUnion fun z _ ↦
    (measurable_noiseBlock hT.measurable hZ₀ n) (measurableSet_singleton z)
  have htail_le_B : ambientTailMass zOrd q pi ≤ μ_Z.real B := by
    have h1 : ambientTailMass zOrd q pi ≤ ∑ z ∈ Finset.univ \ high, pi z := by
      rw [ambientTailMass_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff Subset.rfl hhigh_sub)
        fun z _ _ ↦ noiseBlockProb_nonneg μ_Z T Z₀ n z
    have h2 : ∑ z ∈ Finset.univ \ high, pi z = ∑ z ∈ lowPos, pi z := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ \ high) (fun z ↦ 0 < pi z),
        Finset.sum_eq_zero (s := (Finset.univ \ high).filter fun z ↦ ¬0 < pi z) fun z hz ↦
          le_antisymm (not_lt.mp (Finset.mem_filter.mp hz).2) (noiseBlockProb_nonneg μ_Z T Z₀ n z),
        add_zero]
    have h3 : ∑ z ∈ lowPos, pi z = μ_Z.real B := by
      rw [measureReal_biUnion_finset
        (fun z₁ _ z₂ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage _)
        fun z _ ↦ (measurable_noiseBlock hT.measurable hZ₀ n) (measurableSet_singleton z)]; rfl
    exact h1.trans (h2.trans h3).le
  have hpt_on_B : ∀ ω ∈ B, δ * Real.log 2 ≤ errFun n ω := by
    intro ω hω
    obtain ⟨z, hz_mem, hωz⟩ := Set.mem_iUnion₂.mp hω
    obtain ⟨hz_sdiff, hz_pos⟩ := Finset.mem_filter.mp hz_mem
    have hz_le : pi z ≤ (2 : ℝ) ^ (-(n : ℝ) * (H + δ)) :=
      not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hz_sdiff).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hlt⟩)
    have hpart_mem : noiseBlock T Z₀ n ⁻¹' {z} ∈
        ((binaryNoisePartition Z₀).dynamicalRefinement T n).parts := by
      rw [dynamicalRefinement_binaryNoisePartition, Finpartition.mem_ofFibers_parts]
      exact ⟨ω, by rw [Set.mem_singleton_iff.mp (Set.mem_preimage.mp hωz)]⟩
    have hinfo : MeasureTheory.infoFun μ_Z
        ((binaryNoisePartition Z₀).dynamicalRefinement T n) ω = -Real.log (pi z) := by
      rw [MeasureTheory.infoFun_apply_of_mem μ_Z hpart_mem hωz]; rfl
    have hlog_le : Real.log (pi z) ≤ -(n : ℝ) * (H + δ) * Real.log 2 := by
      linarith [Real.log_le_log hz_pos hz_le, Real.log_rpow two_pos (-(n : ℝ) * (H + δ))]
    have hdiv_ge : (H + δ) * Real.log 2 ≤ (1 / (n : ℝ)) * (-Real.log (pi z)) := by
      rw [one_div, le_inv_mul_iff₀ (Nat.cast_pos.mpr hn)]; linarith
    have hdpe : H * Real.log 2 =
        MeasureTheory.dynamicalPartitionEntropy T μ_Z (binaryNoisePartition Z₀) := by
      dsimp only [H]; rw [binaryEntropyRateBits_def, div_mul_cancel₀ _ hlog2.ne']
    dsimp only [errFun]; rw [hinfo]
    exact (by linarith : δ * Real.log 2 ≤ (1 / (n : ℝ)) * (-Real.log (pi z)) -
      MeasureTheory.dynamicalPartitionEntropy T μ_Z (binaryNoisePartition Z₀)).trans (le_abs_self _)
  have hint_abs : Integrable (errFun n) μ_Z :=
    (((MeasureTheory.integrable_infoFun μ_Z fun _ hC ↦
      (binaryNoisePartition Z₀).measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC
        ).const_mul _).sub (integrable_const _)).abs
  have hmarkov : (δ * Real.log 2) * μ_Z.real B ≤ ∫ ω, errFun n ω ∂μ_Z := by
    calc (δ * Real.log 2) * μ_Z.real B
        = ∫ _ω in B, (δ * Real.log 2) ∂μ_Z := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in B, errFun n ω ∂μ_Z :=
          setIntegral_mono_on (integrable_const _).integrableOn hint_abs.integrableOn hB_meas
            hpt_on_B
      _ ≤ _ := setIntegral_le_integral hint_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
  refine htail_le_B.trans ?_
  rwa [one_div, le_inv_mul_iff₀ (mul_pos hδ hlog2)]

end StationaryErgodicNoise

/-! ### Unconditional random-coding capacity achievability for full and abandoned GRAND -/

section CapacityAchievability

/-- Sample space `(Fin M → (Fin n → ZMod 2)) × Fin M` for a rate-`R_c` random codebook of `M`
uniform binary codewords together with a uniformly chosen transmitted message index. -/
abbrev RandomCodeSample (n M : ℕ) : Type :=
  (Fin M → (Fin n → ZMod 2)) × Fin M

/-- Codebook size `M_n(R_c) = max 1 ⌊2^{n R_c}⌋₊` at blocklength `n` and coding rate `R_c`. -/
def rateCodebookSize (R_c : ℝ) (n : ℕ) : ℕ :=
  max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R_c)⌋₊

/-- Definitional unfolding of `rateCodebookSize`. -/
lemma rateCodebookSize_def (R_c : ℝ) (n : ℕ) :
    rateCodebookSize R_c n = max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R_c)⌋₊ := by rfl

lemma one_le_rateCodebookSize (R_c : ℝ) (n : ℕ) : 1 ≤ rateCodebookSize R_c n :=
  le_max_left 1 _

/-- Positivity instance `rateCodebookSize R_c n ≠ 0` ensuring nonempty message space. -/
instance instNeZeroRateCodebookSize (R_c : ℝ) (n : ℕ) : NeZero (rateCodebookSize R_c n) :=
  ⟨Nat.ne_of_gt (one_le_rateCodebookSize R_c n)⟩

/-- Joint random-coding and stationary-noise measure `(uniformOn univ).prod μ_Z` at blocklength
`n` and codebook size `M`. -/
def stationaryEnsembleMeasure {Ω_Z : Type*} [MeasurableSpace Ω_Z] (μ_Z : Measure Ω_Z)
    (n M : ℕ) : Measure (RandomCodeSample n M × Ω_Z) :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (RandomCodeSample n M))).prod μ_Z

/-- Definitional unfolding of `stationaryEnsembleMeasure`. -/
lemma stationaryEnsembleMeasure_def {Ω_Z : Type*} [MeasurableSpace Ω_Z] (μ_Z : Measure Ω_Z)
    (n M : ℕ) :
    stationaryEnsembleMeasure μ_Z n M =
      (ProbabilityTheory.uniformOn (Set.univ : Set (RandomCodeSample n M))).prod μ_Z := by rfl

/-- `stationaryEnsembleMeasure μ_Z n M` is a probability measure whenever `M ≠ 0`. -/
instance instIsProbabilityMeasureStationaryEnsembleMeasure {Ω_Z : Type*} [MeasurableSpace Ω_Z]
    (μ_Z : Measure Ω_Z) [IsProbabilityMeasure μ_Z] (n M : ℕ) [NeZero M] :
    IsProbabilityMeasure (stationaryEnsembleMeasure μ_Z n M) := by
  rw [stationaryEnsembleMeasure_def]; infer_instance

/-- Random codebook `C_n = {G(0), ..., G(M - 1)}` on `RandomCodeSample n M × Ω_Z`. -/
def ensembleCodebook {Ω_Z : Type*} {n M : ℕ} (ω : RandomCodeSample n M × Ω_Z) :
    Finset (Fin n → ZMod 2) :=
  Finset.univ.image ω.1.1

/-- Definitional unfolding of `ensembleCodebook`. -/
lemma ensembleCodebook_def {Ω_Z : Type*} {n M : ℕ} (ω : RandomCodeSample n M × Ω_Z) :
    ensembleCodebook ω = Finset.univ.image ω.1.1 := by rfl

/-- Transmitted codeword `X^n = G(m)` on `RandomCodeSample n M × Ω_Z`. -/
def ensembleCodeword {Ω_Z : Type*} {n M : ℕ} (ω : RandomCodeSample n M × Ω_Z) :
    Fin n → ZMod 2 :=
  ω.1.1 ω.1.2

/-- Definitional unfolding of `ensembleCodeword`. -/
lemma ensembleCodeword_def {Ω_Z : Type*} {n M : ℕ} (ω : RandomCodeSample n M × Ω_Z) :
    ensembleCodeword ω = ω.1.1 ω.1.2 := by rfl

/-- Received BPSK channel vector `R^n_i = bpskSymbol (X^n_i + Z^n_i)` for binary additive noise. -/
def ensembleReceivedVec {Ω_Z : Type*} (T : Ω_Z → Ω_Z) (Z₀ : Ω_Z → ZMod 2) (n M : ℕ)
    (ω : RandomCodeSample n M × Ω_Z) : Fin n → ℝ :=
  fun i ↦ bpskSymbol (ω.1.1 ω.1.2 i + noiseBlock T Z₀ n ω.2 i)

/-- Definitional unfolding of `ensembleReceivedVec`. -/
lemma ensembleReceivedVec_def {Ω_Z : Type*} (T : Ω_Z → Ω_Z) (Z₀ : Ω_Z → ZMod 2) (n M : ℕ)
    (ω : RandomCodeSample n M × Ω_Z) :
    ensembleReceivedVec T Z₀ n M ω =
      fun i ↦ bpskSymbol (ω.1.1 ω.1.2 i + noiseBlock T Z₀ n ω.2 i) := by rfl

lemma measurable_ensembleCodeword {Ω_Z : Type*} [MeasurableSpace Ω_Z] {n M : ℕ} :
    Measurable (ensembleCodeword (Ω_Z := Ω_Z) (n := n) (M := M)) :=
  (measurable_of_finite fun p : RandomCodeSample n M ↦ p.1 p.2).comp measurable_fst

lemma measurable_ensembleReceivedVec {Ω_Z : Type*} [MeasurableSpace Ω_Z] {T : Ω_Z → Ω_Z}
    {Z₀ : Ω_Z → ZMod 2} (hT : Measurable T) (hZ₀ : Measurable Z₀) (n M : ℕ) :
    Measurable (ensembleReceivedVec T Z₀ n M) :=
  Measurable.of_eval fun i ↦
    (measurable_of_finite fun p : ZMod 2 × ZMod 2 ↦ bpskSymbol (p.1 + p.2)).comp
      (((measurable_pi_apply i).comp measurable_ensembleCodeword).prodMk
        ((measurable_pi_apply i).comp ((measurable_noiseBlock hT hZ₀ n).comp measurable_snd)))

lemma measurable_thresholdHardDecision : Measurable thresholdHardDecision := by
  have heq : thresholdHardDecision = fun r : ℝ ↦ if r ∈ Set.Iio (0 : ℝ) then (1 : ZMod 2) else 0 :=
    funext thresholdHardDecision_def
  rw [heq]
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma word_add_self {n : ℕ} (u : Fin n → ZMod 2) : u + u = 0 :=
  funext fun i ↦ zmod2_add_self (u i)

private lemma thresholdHardDecision_bpskSymbol (b : ZMod 2) :
    thresholdHardDecision (bpskSymbol b) = b := by
  fin_cases b
  · change thresholdHardDecision (bpskSymbol 0) = 0
    rw [thresholdHardDecision_def, bpskSymbol_zero]; norm_num
  · change thresholdHardDecision (bpskSymbol 1) = 1
    rw [thresholdHardDecision_def, bpskSymbol_one]; norm_num

private lemma bpskSymbol_injective : Function.Injective bpskSymbol :=
  Function.LeftInverse.injective thresholdHardDecision_bpskSymbol

private lemma hardDecisionVec_ensembleReceivedVec {Ω_Z : Type*} (T : Ω_Z → Ω_Z)
    (Z₀ : Ω_Z → ZMod 2) (n M : ℕ) (ω : RandomCodeSample n M × Ω_Z) :
    hardDecisionVec thresholdHardDecision (ensembleReceivedVec T Z₀ n M ω) =
      ω.1.1 ω.1.2 + noiseBlock T Z₀ n ω.2 := by
  ext i; simp [ensembleReceivedVec_def, thresholdHardDecision_bpskSymbol]

private lemma noiseEffect_ensembleReceivedVec {Ω_Z : Type*} (T : Ω_Z → Ω_Z)
    (Z₀ : Ω_Z → ZMod 2) (n M : ℕ) (ω : RandomCodeSample n M × Ω_Z) :
    noiseEffect (hardDecisionVec thresholdHardDecision (ensembleReceivedVec T Z₀ n M ω))
      (ensembleCodeword ω) = noiseBlock T Z₀ n ω.2 := by
  rw [hardDecisionVec_ensembleReceivedVec, ensembleCodeword_def, noiseEffect_def,
    add_comm (ω.1.1 ω.1.2) _, add_assoc, word_add_self, add_zero]

private lemma card_codewords_coord_shift_eq {n M : ℕ} (k : Fin M)
    (f : (Fin M → (Fin n → ZMod 2)) → (Fin n → ZMod 2))
    (hf : ∀ G d, f (Function.update G k (G k + d)) = f G + d) (v : Fin n → ZMod 2) :
    (Finset.univ.filter fun G ↦ f G = v).card * 2 ^ n =
      Fintype.card (Fin M → (Fin n → ZMod 2)) := by
  have hinv (d : Fin n → ZMod 2) (G : Fin M → (Fin n → ZMod 2)) :
      Function.update (Function.update G k (G k + d)) k
        (Function.update G k (G k + d) k + d) = G := by
    funext j; by_cases hjk : j = k
    · subst hjk; simp [add_assoc, word_add_self]
    · simp [Function.update_of_ne hjk]
  have hbij (u : Fin n → ZMod 2) :
      (Finset.univ.filter fun G ↦ f G = v).card = (Finset.univ.filter fun G ↦ f G = u).card := by
    refine Finset.card_bij (fun G _ ↦ Function.update G k (G k + (v + u))) ?_ ?_ ?_
    · intro G hG
      rw [Finset.mem_filter] at hG ⊢
      exact ⟨Finset.mem_univ _, by rw [hf, hG.2, ← add_assoc, word_add_self, zero_add]⟩
    · intro G₁ _ G₂ _ h
      have := congrArg (fun G ↦ Function.update G k (G k + (v + u))) h
      simpa only [hinv] using this
    · intro G hG
      refine ⟨Function.update G k (G k + (v + u)), ?_, hinv (v + u) G⟩
      rw [Finset.mem_filter] at hG ⊢
      exact ⟨Finset.mem_univ _,
        by rw [hf, hG.2, add_comm v u, ← add_assoc, word_add_self, zero_add]⟩
  have hpart : ∑ u : Fin n → ZMod 2, (Finset.univ.filter fun G ↦ f G = u).card =
      Fintype.card (Fin M → (Fin n → ZMod 2)) := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := f)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  simp_rw [← hbij] at hpart
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    smul_eq_mul, mul_comm] at hpart

private lemma uniformOn_codeSample_eval_eq (n M : ℕ) [NeZero M] (x : Fin n → ZMod 2) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (RandomCodeSample n M)))
      {p : RandomCodeSample n M | p.1 p.2 = x} = (2 ^ n : ℝ≥0∞)⁻¹ := by
  set T : Finset (RandomCodeSample n M) := Finset.univ.filter fun p ↦ p.1 p.2 = x
  have hset : {p : RandomCodeSample n M | p.1 p.2 = x} = (T : Set (RandomCodeSample n M)) := by
    ext; simp [T]
  rw [← Finset.coe_univ, hset, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_univ]
  have hcard : T.card * 2 ^ n = Fintype.card (RandomCodeSample n M) := by
    have hprod : T.card =
        ∑ m : Fin M, (Finset.univ.filter fun G : Fin M → (Fin n → ZMod 2) ↦ G m = x).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by injection h with hm hG; subst hm; subst hG; rfl)
        (fun ⟨m, G⟩ hG ↦ ⟨(G, m), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hG).2).2⟩, rfl⟩)
    rw [hprod, Finset.sum_mul]
    simp_rw [card_codewords_coord_shift_eq _ (fun G ↦ G _) (fun _ _ ↦ Function.update_self ..) x]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_prod,
      Fintype.card_fin, mul_comm]
  have hcast : (T.card : ℝ≥0∞) * (2 ^ n : ℝ≥0∞) = (Fintype.card (RandomCodeSample n M) : ℝ≥0∞) := by
    exact_mod_cast hcard
  have hne0 : (Fintype.card (RandomCodeSample n M) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT0 : (T.card : ℝ≥0∞) ≠ 0 := fun h0 ↦ hne0 (by rw [← hcast, h0, zero_mul])
  rw [← hcast, ENNReal.div_eq_inv_mul, mul_comm (T.card : ℝ≥0∞),
    ENNReal.mul_inv (Or.inl (pow_ne_zero n (by norm_num))) (Or.inr (by finiteness)),
    mul_assoc, ENNReal.inv_mul_cancel hT0 (ENNReal.natCast_ne_top _), mul_one]

private lemma uniformOn_codeSample_exists_collision_le (n M : ℕ) [NeZero M]
    (v : Fin n → ZMod 2) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (RandomCodeSample n M))).real
      {p : RandomCodeSample n M | ∃ k : Fin M, k ≠ p.2 ∧ p.1 p.2 + p.1 k = v} ≤
        (M : ℝ) / (2 ^ n : ℝ) := by
  set S : Finset (RandomCodeSample n M) :=
    Finset.univ.filter fun p : RandomCodeSample n M ↦ ∃ k : Fin M, k ≠ p.2 ∧ p.1 p.2 + p.1 k = v
  have hS_set : {p : RandomCodeSample n M | ∃ k : Fin M, k ≠ p.2 ∧ p.1 p.2 + p.1 k = v} =
      (S : Set (RandomCodeSample n M)) := by ext; simp [S]
  rw [← Finset.coe_univ, hS_set, Measure.real, ProbabilityTheory.uniformOn_apply_finset,
    Finset.univ_inter, Finset.card_univ, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  have hS_bound : S.card * 2 ^ n ≤ M * Fintype.card (RandomCodeSample n M) := by
    have hsub : S ⊆ Finset.univ.biUnion fun m : Fin M ↦
        (Finset.univ.filter fun k : Fin M ↦ k ≠ m).biUnion fun k ↦
          (Finset.univ.filter fun G : Fin M → (Fin n → ZMod 2) ↦ G m + G k = v).image (·, m) := by
      intro ⟨G, m⟩ hp
      obtain ⟨k, hkm, hGk⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩,
          Finset.mem_image.mpr ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGk⟩, rfl⟩⟩⟩
    have hle : S.card ≤ ∑ m : Fin M, ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k ≠ m),
        (Finset.univ.filter fun G : Fin M → (Fin n → ZMod 2) ↦ G m + G k = v).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)))
    calc S.card * 2 ^ n
        ≤ ∑ m : Fin M, ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k ≠ m),
            (Finset.univ.filter fun G : Fin M → (Fin n → ZMod 2) ↦ G m + G k = v).card * 2 ^ n := by
          refine (Nat.mul_le_mul_right _ hle).trans_eq ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      _ = ∑ m : Fin M, ∑ _k ∈ Finset.univ.filter (fun k : Fin M ↦ k ≠ m),
            Fintype.card (Fin M → (Fin n → ZMod 2)) := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          exact card_codewords_coord_shift_eq k (fun G ↦ G m + G k) (fun G d ↦ by
            rw [Function.update_of_ne (Finset.mem_filter.mp hk).2.symm, Function.update_self,
              add_assoc]) v
      _ ≤ ∑ _m : Fin M, M * Fintype.card (Fin M → (Fin n → ZMod 2)) :=
          Finset.sum_le_sum fun _ _ ↦ by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M))
      _ = M * Fintype.card (RandomCodeSample n M) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Fintype.card_prod, Fintype.card_fin]; ring
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)]
  exact_mod_cast hS_bound

/-- Under `stationaryEnsembleMeasure`, on every BPSK output `fun i ↦ bpskSymbol (y i)`,
`condNoisePosterior` equals the exact stationary block PMF `noiseBlockProb` everywhere. -/
theorem condNoisePosterior_stationaryEnsemble_eq {Ω_Z : Type*} [MeasurableSpace Ω_Z]
    (μ_Z : Measure Ω_Z) [IsProbabilityMeasure μ_Z] {T : Ω_Z → Ω_Z} {Z₀ : Ω_Z → ZMod 2}
    (hT : Measurable T) (hZ₀ : Measurable Z₀) (n M : ℕ) [NeZero M]
    (y z : Fin n → ZMod 2) :
    condNoisePosterior (stationaryEnsembleMeasure μ_Z n M)
      ensembleCodeword (ensembleReceivedVec T Z₀ n M) thresholdHardDecision
      (fun i ↦ bpskSymbol (y i)) z = noiseBlockProb μ_Z T Z₀ n z := by
  let R := ensembleReceivedVec T Z₀ n M
  let Z : RandomCodeSample n M × Ω_Z → (Fin n → ZMod 2) :=
    fun ω ↦ noiseEffect (hardDecisionVec thresholdHardDecision (R ω)) (ensembleCodeword ω)
  have hR : Measurable R := measurable_ensembleReceivedVec hT hZ₀ n M
  have hZ : Measurable Z :=
    measurable_noiseEffect_rv measurable_ensembleCodeword hR measurable_thresholdHardDecision
  let r_y : Fin n → ℝ := fun i ↦ bpskSymbol (y i)
  have hpre_R : R ⁻¹' {r_y} =
      {ω : RandomCodeSample n M × Ω_Z | ω.1.1 ω.1.2 + noiseBlock T Z₀ n ω.2 = y} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, R, r_y,
      ensembleReceivedVec_def, funext_iff, bpskSymbol_injective.eq_iff, Pi.add_apply]
  have hmap_R : (stationaryEnsembleMeasure μ_Z n M).map R {r_y} = (2 ^ n : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply hR (measurableSet_singleton r_y), hpre_R,
      stationaryEnsembleMeasure_def, Measure.prod_apply_symm]
    · have hslice (ω_Z : Ω_Z) :
          (ProbabilityTheory.uniformOn (Set.univ : Set (RandomCodeSample n M)))
            ((fun p : RandomCodeSample n M ↦ (p, ω_Z)) ⁻¹'
              {ω | ω.1.1 ω.1.2 + noiseBlock T Z₀ n ω.2 = y}) = (2 ^ n : ℝ≥0∞)⁻¹ := by
        have heq : ((fun p : RandomCodeSample n M ↦ (p, ω_Z)) ⁻¹'
              {ω | ω.1.1 ω.1.2 + noiseBlock T Z₀ n ω.2 = y}) =
            {p : RandomCodeSample n M | p.1 p.2 = y + noiseBlock T Z₀ n ω_Z} := by
          ext p; change (_ = _) ↔ (_ = _)
          exact ⟨fun h ↦ by rw [← h, add_assoc, word_add_self, add_zero],
            fun h ↦ by rw [h, add_assoc, word_add_self, add_zero]⟩
        rw [heq, uniformOn_codeSample_eval_eq]
      rw [lintegral_congr hslice, lintegral_const, measure_univ, mul_one]
    · exact measurableSet_eq_fun
        ((measurable_of_finite fun q : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ q.1 + q.2).comp
          (measurable_ensembleCodeword.prodMk
            ((measurable_noiseBlock hT hZ₀ n).comp measurable_snd)))
        measurable_const
  have hmap_R_ne0 : (stationaryEnsembleMeasure μ_Z n M).map R {r_y} ≠ 0 :=
    hmap_R ▸ ENNReal.inv_ne_zero.mpr (by finiteness)
  have hjoint : (stationaryEnsembleMeasure μ_Z n M).map (fun ω ↦ (R ω, Z ω)) ({r_y} ×ˢ {z}) =
      (2 ^ n : ℝ≥0∞)⁻¹ * μ_Z {ω_Z | noiseBlock T Z₀ n ω_Z = z} := by
    rw [Measure.map_apply (hR.prodMk hZ)
      ((measurableSet_singleton r_y).prod (measurableSet_singleton z))]
    have hrect : (fun ω ↦ (R ω, Z ω)) ⁻¹' ({r_y} ×ˢ {z}) =
        {p : RandomCodeSample n M | p.1 p.2 = y + z} ×ˢ
          {ω_Z : Ω_Z | noiseBlock T Z₀ n ω_Z = z} := by
      ext ω
      have hZω : Z ω = noiseBlock T Z₀ n ω.2 := noiseEffect_ensembleReceivedVec T Z₀ n M ω
      have hRω : R ω = r_y ↔ ω.1.1 ω.1.2 + noiseBlock T Z₀ n ω.2 = y := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using Set.ext_iff.mp hpre_R ω
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        hZω, hRω]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [← h1, h2, add_assoc, word_add_self, add_zero], h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2, add_assoc, word_add_self, add_zero], h2⟩⟩
    rw [hrect, stationaryEnsembleMeasure_def, Measure.prod_prod, uniformOn_codeSample_eval_eq]
  rw [condNoisePosterior_def, Measure.real,
    ProbabilityTheory.condDistrib_apply_of_ne_zero hR hZ r_y hmap_R_ne0 {z}, hmap_R, hjoint,
    inv_inv, ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero n (by norm_num)) (by finiteness),
    one_mul]
  rfl

/-- Canonical posterior query order for the stationary random-coding ensemble at `(n, M)`. -/
def ensemblePosteriorOrder {Ω_Z : Type*} [MeasurableSpace Ω_Z] (μ_Z : Measure Ω_Z)
    [IsProbabilityMeasure μ_Z] (T : Ω_Z → Ω_Z) (Z₀ : Ω_Z → ZMod 2) (n M : ℕ) [NeZero M]
    (r : Fin n → ℝ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  canonicalPosteriorOrder (condNoisePosterior (stationaryEnsembleMeasure μ_Z n M)
    ensembleCodeword (ensembleReceivedVec T Z₀ n M) thresholdHardDecision r)

/-- Definitional unfolding of `ensemblePosteriorOrder`. -/
lemma ensemblePosteriorOrder_def {Ω_Z : Type*} [MeasurableSpace Ω_Z] (μ_Z : Measure Ω_Z)
    [IsProbabilityMeasure μ_Z] (T : Ω_Z → Ω_Z) (Z₀ : Ω_Z → ZMod 2) (n M : ℕ) [NeZero M]
    (r : Fin n → ℝ) :
    ensemblePosteriorOrder μ_Z T Z₀ n M r =
      canonicalPosteriorOrder (condNoisePosterior (stationaryEnsembleMeasure μ_Z n M)
        ensembleCodeword (ensembleReceivedVec T Z₀ n M) thresholdHardDecision r) := by rfl

lemma measurable_ensemblePosteriorOrder {Ω_Z : Type*} [MeasurableSpace Ω_Z] (μ_Z : Measure Ω_Z)
    [IsProbabilityMeasure μ_Z] (T : Ω_Z → Ω_Z) (Z₀ : Ω_Z → ZMod 2) (n M : ℕ) [NeZero M] :
    Measurable (fun r (j : Fin (2 ^ n)) ↦ ensemblePosteriorOrder μ_Z T Z₀ n M r j) :=
  measurable_canonicalPosteriorOrder
    (measurable_condNoisePosterior (stationaryEnsembleMeasure μ_Z n M)
      ensembleCodeword (ensembleReceivedVec T Z₀ n M) thresholdHardDecision)

private lemma fullGrandBlockErrorProb_stationaryEnsemble_le {Ω_Z : Type*} [MeasurableSpace Ω_Z]
    (μ_Z : Measure Ω_Z) [IsProbabilityMeasure μ_Z] {T : Ω_Z → Ω_Z} {Z₀ : Ω_Z → ZMod 2}
    (hT : Measurable T) (hZ₀ : Measurable Z₀) (n M : ℕ) [NeZero M] (K : ℕ) :
    fullGrandBlockErrorProb (stationaryEnsembleMeasure μ_Z n M)
      ensembleCodebook ensembleCodeword (ensembleReceivedVec T Z₀ n M) thresholdHardDecision
      (ensemblePosteriorOrder μ_Z T Z₀ n M) ≤
      ambientTailMass (canonicalPosteriorOrder (noiseBlockProb μ_Z T Z₀ n)) K
        (noiseBlockProb μ_Z T Z₀ n) + (M : ℝ) * (K : ℝ) / (2 ^ n : ℝ) := by
  let R := ensembleReceivedVec T Z₀ n M
  let zOrd₀ := canonicalPosteriorOrder (noiseBlockProb μ_Z T Z₀ n)
  have hzOrd_pt (ω : RandomCodeSample n M × Ω_Z) :
      ensemblePosteriorOrder μ_Z T Z₀ n M (R ω) = zOrd₀ := by
    rw [ensemblePosteriorOrder_def]; congr 1; ext z
    exact condNoisePosterior_stationaryEnsemble_eq μ_Z hT hZ₀ n M
      (ω.1.1 ω.1.2 + noiseBlock T Z₀ n ω.2) z
  let E₁ : Set (RandomCodeSample n M × Ω_Z) :=
    Set.univ ×ˢ {ω_Z : Ω_Z | noiseBlock T Z₀ n ω_Z ∉ queriedSet zOrd₀ K}
  let E₂ : Set (RandomCodeSample n M × Ω_Z) :=
    {ω : RandomCodeSample n M × Ω_Z |
      ∃ k : Fin M, k ≠ ω.1.2 ∧
        (ω.1.1 ω.1.2 + ω.1.1 k) + noiseBlock T Z₀ n ω.2 ∈ queriedSet zOrd₀ K}
  have hsub : {ω : RandomCodeSample n M × Ω_Z |
      fullGrandDecode (hardDecisionVec thresholdHardDecision (R ω)) (ensembleCodebook ω)
        (ensemblePosteriorOrder μ_Z T Z₀ n M (R ω)) ≠ some (ensembleCodeword ω)} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    change fullGrandDecode _ _ _ ≠ _ at hω
    rw [hzOrd_pt ω] at hω
    by_cases hzQ : noiseBlock T Z₀ n ω.2 ∈ queriedSet zOrd₀ K
    · right
      set y := hardDecisionVec thresholdHardDecision (R ω)
      have hny : noiseEffect y (ensembleCodeword ω) = noiseBlock T Z₀ n ω.2 :=
        noiseEffect_ensembleReceivedVec T Z₀ n M ω
      set jx : Fin (2 ^ n) := zOrd₀.symm (noiseBlock T Z₀ n ω.2)
      have hjx_mem : jx ∈ hitIndices y (ensembleCodebook ω) zOrd₀ (2 ^ n) := by
        rw [mem_hitIndices_iff]; refine ⟨jx.2, ?_⟩
        have heq : noiseEffect y (zOrd₀ jx) = ensembleCodeword ω := by
          simp only [jx, Equiv.apply_symm_apply]; rw [← hny, noiseEffect_involutive]
        rw [heq]; exact Finset.mem_image.mpr ⟨ω.1.2, Finset.mem_univ _, rfl⟩
      have hne : (hitIndices y (ensembleCodebook ω) zOrd₀ (2 ^ n)).Nonempty := ⟨jx, hjx_mem⟩
      rw [fullGrandDecode_def, grandDecodePrefix_def, dite_eq_left hne] at hω
      set jm := (hitIndices y (ensembleCodebook ω) zOrd₀ (2 ^ n)).min' hne
      have hjm_mem := Finset.min'_mem (hitIndices y (ensembleCodebook ω) zOrd₀ (2 ^ n)) hne
      have hjm_lt_K : jm.1 < K := lt_of_le_of_lt
        (Fin.le_iff_val_le_val.mp (Finset.min'_le _ jx hjx_mem))
        ((mem_queriedSet_iff zOrd₀ K _).mp hzQ)
      obtain ⟨k, -, hk_eq⟩ := Finset.mem_image.mp ((mem_hitIndices_iff _ _ _ _ jm).mp hjm_mem).2
      refine ⟨k, fun hkm ↦ hω (congrArg some (hkm ▸ hk_eq).symm), ?_⟩
      have hgk : ω.1.1 k = (ω.1.1 ω.1.2 + noiseBlock T Z₀ n ω.2) + zOrd₀ jm := by
        rw [hk_eq, noiseEffect_def]; dsimp only [y, R]; rw [hardDecisionVec_ensembleReceivedVec]
      have hsum_eq : (ω.1.1 ω.1.2 + ω.1.1 k) + noiseBlock T Z₀ n ω.2 = zOrd₀ jm := by
        rw [hgk, ← add_assoc (ω.1.1 ω.1.2), ← add_assoc (ω.1.1 ω.1.2), word_add_self, zero_add,
          add_right_comm, word_add_self, zero_add]
      rw [hsum_eq, mem_queriedSet_iff]; simpa using hjm_lt_K
    · exact Or.inl ⟨Set.mem_univ _, hzQ⟩
  have hE₁ : (stationaryEnsembleMeasure μ_Z n M).real E₁ =
      ambientTailMass zOrd₀ K (noiseBlockProb μ_Z T Z₀ n) := by
    rw [Measure.real, stationaryEnsembleMeasure_def, Measure.prod_prod, measure_univ, one_mul,
      ← Measure.real]
    have hset : {ω_Z : Ω_Z | noiseBlock T Z₀ n ω_Z ∉ queriedSet zOrd₀ K} =
        ⋃ z ∈ Finset.univ \ queriedSet zOrd₀ K, noiseBlock T Z₀ n ⁻¹' {z} := by ext; simp
    rw [hset, measureReal_biUnion_finset
      (fun z₁ _ z₂ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage _)
      fun z _ ↦ (measurable_noiseBlock hT hZ₀ n) (measurableSet_singleton z), ambientTailMass_def]
    rfl
  have hE₂ : (stationaryEnsembleMeasure μ_Z n M).real E₂ ≤ (M : ℝ) * (K : ℝ) / (2 ^ n : ℝ) := by
    have hE₂_meas : MeasurableSet E₂ := by
      have heq : E₂ = (fun ω : RandomCodeSample n M × Ω_Z ↦ (ω.1, noiseBlock T Z₀ n ω.2)) ⁻¹'
          {q | ∃ k : Fin M, k ≠ q.1.2 ∧ (q.1.1 q.1.2 + q.1.1 k) + q.2 ∈ queriedSet zOrd₀ K} := rfl
      rw [heq]
      exact (measurable_fst.prodMk ((measurable_noiseBlock hT hZ₀ n).comp measurable_snd))
        MeasurableSet.of_discrete
    rw [Measure.real, stationaryEnsembleMeasure_def, Measure.prod_apply_symm hE₂_meas]
    have hslice (ω_Z : Ω_Z) :
        (ProbabilityTheory.uniformOn (Set.univ : Set (RandomCodeSample n M)))
          ((fun p : RandomCodeSample n M ↦ (p, ω_Z)) ⁻¹' E₂) ≤
            ENNReal.ofReal ((M : ℝ) * (K : ℝ) / (2 ^ n : ℝ)) := by
      let μc := ProbabilityTheory.uniformOn (Set.univ : Set (RandomCodeSample n M))
      set S_Z := (fun p : RandomCodeSample n M ↦ (p, ω_Z)) ⁻¹' E₂
      have hcov : S_Z ⊆ ⋃ w ∈ queriedSet zOrd₀ K,
          {p : RandomCodeSample n M |
            ∃ k : Fin M, k ≠ p.2 ∧ p.1 p.2 + p.1 k = w + noiseBlock T Z₀ n ω_Z} := by
        intro p ⟨k, hkm, hk_in⟩
        exact Set.mem_iUnion₂.mpr ⟨(p.1 p.2 + p.1 k) + noiseBlock T Z₀ n ω_Z, hk_in, k, hkm,
          by rw [add_assoc, word_add_self, add_zero]⟩
      have hreal : μc.real S_Z ≤ (M : ℝ) * (K : ℝ) / (2 ^ n : ℝ) := by
        calc μc.real S_Z
            ≤ ∑ w ∈ queriedSet zOrd₀ K, μc.real {p : RandomCodeSample n M |
                ∃ k : Fin M, k ≠ p.2 ∧ p.1 p.2 + p.1 k = w + noiseBlock T Z₀ n ω_Z} :=
              (measureReal_mono hcov (measure_ne_top μc _)).trans
                (measureReal_biUnion_finset_le _ _)
          _ ≤ ∑ _w ∈ queriedSet zOrd₀ K, (M : ℝ) / (2 ^ n : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ uniformOn_codeSample_exists_collision_le n M _
          _ = ((queriedSet zOrd₀ K).card : ℝ) * ((M : ℝ) / (2 ^ n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * ((M : ℝ) / (2 ^ n : ℝ)) := by
              have hcle : (queriedSet zOrd₀ K).card ≤ K :=
                (card_queriedSet zOrd₀ K).trans_le (min_le_left _ _)
              gcongr
          _ = (M : ℝ) * (K : ℝ) / (2 ^ n : ℝ) := by ring
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hreal
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((lintegral_mono hslice).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
  rw [fullGrandBlockErrorProb_def]
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le_of_isFiniteMeasure _ E₁ E₂).trans (by linarith [hE₁, hE₂]))

/-- Unconditional full-GRAND capacity achievability over stationary-ergodic binary additive
channels: for any stationary ergodic binary noise process `(Ω_Z, μ_Z, T, Z₀)` and any coding rate
`0 ≤ R_c < 1 - H(Z)`, full GRAND has vanishing random-coding block error probability as `n → ∞`. -/
theorem tendsto_fullGrand_stationaryErgodic_error_zero {Ω_Z : Type*} [MeasurableSpace Ω_Z]
    {μ_Z : Measure Ω_Z} [IsProbabilityMeasure μ_Z] {T : Ω_Z → Ω_Z} (hT : Ergodic T μ_Z)
    {Z₀ : Ω_Z → ZMod 2} (hZ₀ : Measurable Z₀) {R_c : ℝ} (hR0 : 0 ≤ R_c)
    (hRc : R_c < 1 - binaryEntropyRateBits T μ_Z Z₀) :
    Tendsto (fun n : ℕ ↦
      fullGrandBlockErrorProb (stationaryEnsembleMeasure μ_Z n (rateCodebookSize R_c n))
        ensembleCodebook ensembleCodeword (ensembleReceivedVec T Z₀ n (rateCodebookSize R_c n))
        thresholdHardDecision (ensemblePosteriorOrder μ_Z T Z₀ n (rateCodebookSize R_c n)))
      atTop (𝓝 0) := by
  set H := binaryEntropyRateBits T μ_Z Z₀
  set δ := (1 - H - R_c) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let K : ℕ → ℕ := fun n ↦ min (2 ^ n) ⌊(2 : ℝ) ^ ((n : ℝ) * (H + δ))⌋₊
  have hexp0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (-δ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg two_pos.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ))
  refine squeeze_zero (fun _ ↦ fullGrandBlockErrorProb_nonneg _ _ _ _ _ _) (fun n ↦ ?_)
    (by simpa using (tendsto_ambientTailMass_stationaryErgodic_zero hT hZ₀ hδ).add hexp0)
  refine (fullGrandBlockErrorProb_stationaryEnsemble_le μ_Z hT.measurable hZ₀ n
    (rateCodebookSize R_c n) (K n)).trans (add_le_add le_rfl ?_)
  have hM_le : (rateCodebookSize R_c n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R_c) := by
    rw [rateCodebookSize_def, max_eq_right (Nat.le_floor
      (by simpa using Real.one_le_rpow one_lt_two.le (mul_nonneg (Nat.cast_nonneg n) hR0)))]
    exact Nat.floor_le (Real.rpow_nonneg two_pos.le _)
  have hK_le : (K n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (H + δ)) :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (Real.rpow_nonneg two_pos.le _))
  calc (rateCodebookSize R_c n : ℝ) * (K n : ℝ) / (2 ^ n : ℝ)
      ≤ (2 : ℝ) ^ ((n : ℝ) * R_c) * (2 : ℝ) ^ ((n : ℝ) * (H + δ)) / (2 : ℝ) ^ (n : ℝ) := by
        rw [← Real.rpow_natCast 2 n]; gcongr
    _ = (2 : ℝ) ^ ((n : ℝ) * R_c + (n : ℝ) * (H + δ) - (n : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
    _ = ((2 : ℝ) ^ (-δ)) ^ n := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) n, ← Real.rpow_mul two_pos.le]
        congr 1; dsimp [δ]; ring

/-- Stationary-ergodic capacity achievability of abandoned GRAND for general tail-calibrated
abandonment rules: for any rate `0 ≤ R_c < 1 - H(Z)` and any sequence of measurable abandonment
rules `q_n` whose conditional ambient tail mass is bounded a.e. by `ε_n → 0`, abandoned GRAND has
vanishing block error probability as `n → ∞`. -/
theorem tendsto_abandonedGrand_stationaryErgodic_error_zero {Ω_Z : Type*} [MeasurableSpace Ω_Z]
    {μ_Z : Measure Ω_Z} [IsProbabilityMeasure μ_Z] {T : Ω_Z → Ω_Z} (hT : Ergodic T μ_Z)
    {Z₀ : Ω_Z → ZMod 2} (hZ₀ : Measurable Z₀) {R_c : ℝ} (hR0 : 0 ≤ R_c)
    (hRc : R_c < 1 - binaryEntropyRateBits T μ_Z Z₀)
    {q_n : ∀ n, (Fin n → ℝ) → ℕ} {ε : ℕ → ℝ} (hq_n : ∀ n, Measurable (q_n n))
    (hε : ∀ n, ∀ᵐ r ∂((stationaryEnsembleMeasure μ_Z n (rateCodebookSize R_c n)).map
        (ensembleReceivedVec T Z₀ n (rateCodebookSize R_c n))),
      ambientTailMass (ensemblePosteriorOrder μ_Z T Z₀ n (rateCodebookSize R_c n) r) (q_n n r)
        (condNoisePosterior (stationaryEnsembleMeasure μ_Z n (rateCodebookSize R_c n))
          ensembleCodeword (ensembleReceivedVec T Z₀ n (rateCodebookSize R_c n))
          thresholdHardDecision r) ≤ ε n)
    (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      abandonedGrandBlockErrorProb (stationaryEnsembleMeasure μ_Z n (rateCodebookSize R_c n))
        ensembleCodebook ensembleCodeword (ensembleReceivedVec T Z₀ n (rateCodebookSize R_c n))
        thresholdHardDecision (ensemblePosteriorOrder μ_Z T Z₀ n (rateCodebookSize R_c n))
        (q_n n)) atTop (𝓝 0) :=
  tendsto_abandonedGrandBlockErrorProb_zero
    (fun n ↦ stationaryEnsembleMeasure μ_Z n (rateCodebookSize R_c n))
    (fun _ ↦ ensembleCodebook)
    (fun _ ↦ measurable_ensembleCodeword)
    (fun n ↦ measurable_ensembleReceivedVec hT.measurable hZ₀ n _)
    (fun _ ↦ measurable_thresholdHardDecision)
    (fun n ↦ measurable_ensemblePosteriorOrder μ_Z T Z₀ n (rateCodebookSize R_c n))
    hq_n hε (tendsto_fullGrand_stationaryErgodic_error_zero hT hZ₀ hR0 hRc) hε0

/-- Unconditional capacity achievability of abandoned GRAND with explicit `2^{n(H(Z)+δ)}`
abandonment threshold: for every rate `0 ≤ R_c < 1 - H(Z)` and every `δ > 0`, abandoning after
`min (2^n) ⌊2^{n(H(Z) + δ)}⌋₊` queries achieves vanishing block error probability as `n → ∞`. -/
theorem tendsto_abandonedGrand_guessworkThreshold_error_zero {Ω_Z : Type*} [MeasurableSpace Ω_Z]
    {μ_Z : Measure Ω_Z} [IsProbabilityMeasure μ_Z] {T : Ω_Z → Ω_Z} (hT : Ergodic T μ_Z)
    {Z₀ : Ω_Z → ZMod 2} (hZ₀ : Measurable Z₀) {R_c : ℝ} (hR0 : 0 ≤ R_c)
    (hRc : R_c < 1 - binaryEntropyRateBits T μ_Z Z₀) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      abandonedGrandBlockErrorProb (stationaryEnsembleMeasure μ_Z n (rateCodebookSize R_c n))
        ensembleCodebook ensembleCodeword (ensembleReceivedVec T Z₀ n (rateCodebookSize R_c n))
        thresholdHardDecision (ensemblePosteriorOrder μ_Z T Z₀ n (rateCodebookSize R_c n))
        (fun _ ↦ min (2 ^ n) ⌊(2 : ℝ) ^ ((n : ℝ) * (binaryEntropyRateBits T μ_Z Z₀ + δ))⌋₊))
      atTop (𝓝 0) := by
  let q_const : ∀ n, (Fin n → ℝ) → ℕ :=
    fun n _ ↦ min (2 ^ n) ⌊(2 : ℝ) ^ ((n : ℝ) * (binaryEntropyRateBits T μ_Z Z₀ + δ))⌋₊
  let ε : ℕ → ℝ := fun n ↦
    ambientTailMass (canonicalPosteriorOrder (noiseBlockProb μ_Z T Z₀ n))
      (min (2 ^ n) ⌊(2 : ℝ) ^ ((n : ℝ) * (binaryEntropyRateBits T μ_Z Z₀ + δ))⌋₊)
      (noiseBlockProb μ_Z T Z₀ n)
  refine tendsto_abandonedGrand_stationaryErgodic_error_zero hT hZ₀ hR0 hRc
    (q_n := q_const) (ε := ε) (fun _ ↦ measurable_const) (fun n ↦ ?_)
    (tendsto_ambientTailMass_stationaryErgodic_zero hT hZ₀ hδ)
  have hR_n := measurable_ensembleReceivedVec hT.measurable hZ₀ n (rateCodebookSize R_c n)
  have hm_tail := measurable_ambientTailMass_condNoisePosterior
    (stationaryEnsembleMeasure μ_Z n (rateCodebookSize R_c n)) ensembleCodeword
    (ensembleReceivedVec T Z₀ n (rateCodebookSize R_c n)) thresholdHardDecision
    (measurable_ensemblePosteriorOrder μ_Z T Z₀ n (rateCodebookSize R_c n))
    (measurable_const : Measurable (q_const n))
  rw [ae_map_iff hR_n.aemeasurable (measurableSet_le hm_tail measurable_const)]
  refine Eventually.of_forall fun ω ↦ ?_
  have hpost : condNoisePosterior (stationaryEnsembleMeasure μ_Z n (rateCodebookSize R_c n))
      ensembleCodeword (ensembleReceivedVec T Z₀ n (rateCodebookSize R_c n)) thresholdHardDecision
      (ensembleReceivedVec T Z₀ n (rateCodebookSize R_c n) ω) = noiseBlockProb μ_Z T Z₀ n :=
    funext fun z ↦ condNoisePosterior_stationaryEnsemble_eq μ_Z hT.measurable hZ₀ n
      (rateCodebookSize R_c n) (ω.1.1 ω.1.2 + noiseBlock T Z₀ n ω.2) z
  change ambientTailMass (ensemblePosteriorOrder _ _ _ _ _ _) _ _ ≤ ε n
  rw [ensemblePosteriorOrder_def, hpost]

end CapacityAchievability

/-! ### Concrete non-degenerate Bernoulli(`1/4`) stationary-ergodic witness -/

section NonVacuityWitness

private lemma ergodic_shift_infinitePi {A : Type*} [MeasurableSpace A] (p : Measure A)
    [IsProbabilityMeasure p] :
    Ergodic (TauCeti.Probability.shift A) (Measure.infinitePi fun _ : ℕ ↦ p) := by
  set μ := Measure.infinitePi fun _ : ℕ ↦ p
  refine Ergodic.of_preimage_eq (MeasureTheory.measurePreserving_shift_infinitePi p) ?_
  intro s hs hinv
  have htail : MeasurableSet[TauCeti.Probability.pathTail A] s :=
    TauCeti.Probability.invariants_shift_le_pathTail _
      (MeasurableSpace.measurableSet_invariants.mpr ⟨hs, hinv⟩)
  rw [TauCeti.Probability.pathTail_eq_tailProcess,
    TauCeti.Probability.tailProcess_eq_limsup] at htail
  have hind : ProbabilityTheory.iIndepFun (fun (k : ℕ) (ω : ℕ → A) ↦ ω k) μ :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ a ↦ a) (fun _ ↦ measurable_id)
  rcases ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop
      (fun k ↦ (measurable_pi_apply k).comap_le) hind htail with h0 | h1
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (by rw [ae_iff]; simpa using h0))
  · exact eventuallyEmptyOrUniv_iff.mpr
      (Or.inl (by rw [ae_iff]; exact (prob_compl_eq_zero_iff hs).mpr h1))

/-- Biased Bernoulli(`1/4`) single-bit noise law `(3/4) δ_0 + (1/4) δ_1` on `ZMod 2`. -/
def bernoulliQuarterLaw : Measure (ZMod 2) :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 1

/-- Definitional unfolding of `bernoulliQuarterLaw`. -/
lemma bernoulliQuarterLaw_def :
    bernoulliQuarterLaw =
      ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 1 := by
  rfl

/-- `bernoulliQuarterLaw` is a probability measure on `ZMod 2`. -/
instance instIsProbabilityMeasureBernoulliQuarterLaw :
    IsProbabilityMeasure bernoulliQuarterLaw := by
  refine ⟨?_⟩
  rw [bernoulliQuarterLaw_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one, smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma bernoulliQuarterLaw_real_zero : bernoulliQuarterLaw.real {0} = 3 / 4 := by
  have h10 : (1 : ZMod 2) ∉ ({0} : Set (ZMod 2)) := by decide
  simp [Measure.real, bernoulliQuarterLaw_def, h10]; norm_num

private lemma bernoulliQuarterLaw_real_one : bernoulliQuarterLaw.real {1} = 1 / 4 := by
  have h01 : (0 : ZMod 2) ∉ ({1} : Set (ZMod 2)) := by decide
  simp [Measure.real, bernoulliQuarterLaw_def, h01]

/-- Concrete non-degenerate stationary-ergodic binary noise system (the one-sided Bernoulli(`1/4`)
shift on `ℕ → ZMod 2`) satisfying `0 < H(Z) < 1`, `R_c = 1 / 10 < 1 - H(Z)`, and all hypotheses
and conclusions of `posterior_tail_abandonment_canonicalOrder`,
`tendsto_fullGrand_stationaryErgodic_error_zero`, and
`tendsto_abandonedGrand_guessworkThreshold_error_zero` simultaneously. -/
theorem bernoulli_quarter_stationary_ergodic_nonvacuous :
    let μ_Z : Measure (ℕ → ZMod 2) := Measure.infinitePi fun _ : ℕ ↦ bernoulliQuarterLaw
    let T : (ℕ → ZMod 2) → (ℕ → ZMod 2) := TauCeti.Probability.shift (ZMod 2)
    let Z₀ : (ℕ → ZMod 2) → ZMod 2 := fun ω ↦ ω 0
    let H : ℝ := binaryEntropyRateBits T μ_Z Z₀
    let R_c : ℝ := 1 / 10
    let δ : ℝ := 1 / 40
    Ergodic T μ_Z ∧ Measurable Z₀ ∧ 0 < H ∧ H < 1 ∧ R_c < 1 - H ∧ H + δ < 1 - R_c ∧
    Tendsto (fun n : ℕ ↦
      fullGrandBlockErrorProb (stationaryEnsembleMeasure μ_Z n (rateCodebookSize R_c n))
        ensembleCodebook ensembleCodeword (ensembleReceivedVec T Z₀ n (rateCodebookSize R_c n))
        thresholdHardDecision (ensemblePosteriorOrder μ_Z T Z₀ n (rateCodebookSize R_c n)))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
      abandonedGrandBlockErrorProb (stationaryEnsembleMeasure μ_Z n (rateCodebookSize R_c n))
        ensembleCodebook ensembleCodeword (ensembleReceivedVec T Z₀ n (rateCodebookSize R_c n))
        thresholdHardDecision (ensemblePosteriorOrder μ_Z T Z₀ n (rateCodebookSize R_c n))
        (fun _ ↦ min (2 ^ n) ⌊(2 : ℝ) ^ ((n : ℝ) * (H + δ))⌋₊)) atTop (𝓝 0) := by
  intro μ_Z T Z₀ H R_c δ
  have hErg : Ergodic T μ_Z := ergodic_shift_infinitePi bernoulliQuarterLaw
  have hZ₀ : Measurable Z₀ := measurable_pi_apply 0
  have hKS := MeasureTheory.kolmogorovSinaiEntropy_shift_infinitePi bernoulliQuarterLaw
  have hgen : MeasureTheory.kolmogorovSinaiEntropy T μ_Z =
      ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy T μ_Z (binaryNoisePartition Z₀)) := by
    refine hErg.toMeasurePreserving.kolmogorovSinaiEntropy_eq_of_generateFrom_eq
      (le_antisymm ?_ (MeasurableSpace.generateFrom_le fun B hB ↦ ?_))
    · refine iSup_le fun j E ⟨S, _, hS⟩ ↦ ?_
      rw [← hS, show (fun ω : ℕ → ZMod 2 ↦ ω j) ⁻¹' S =
          ⋃ a ∈ S, (fun ω : ℕ → ZMod 2 ↦ ω j) ⁻¹' {a} by ext; simp]
      refine (Set.toFinite S).measurableSet_biUnion fun a _ ↦
        MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j, ?_⟩)
      rw [binaryNoisePartition_def, preimage_ofFibers_local, mem_coe,
        Finpartition.mem_ofFibers_parts]
      exact ⟨fun _ ↦ a, by ext ω; simp [T, Z₀, TauCeti.Probability.shift_iterate_apply]⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB
      exact Finpartition.measurableSet_of_mem_preimage
        (fun _ hA ↦ Finpartition.measurableSet_of_mem_ofFibers hZ₀ hA)
        (hErg.measurable.iterate j) hj
  have hsum_nn : 0 ≤ ∑ a : ZMod 2, Real.negMulLog (bernoulliQuarterLaw.real {a}) :=
    Finset.sum_nonneg fun _ _ ↦ Real.negMulLog_nonneg measureReal_nonneg
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hdpe_eq : MeasureTheory.dynamicalPartitionEntropy T μ_Z (binaryNoisePartition Z₀) =
      ∑ a : ZMod 2, Real.negMulLog (bernoulliQuarterLaw.real {a}) := by
    rw [hKS] at hgen
    exact ((ENNReal.ofReal_eq_ofReal_iff hsum_nn
      (MeasureTheory.dynamicalPartitionEntropy_nonneg T (binaryNoisePartition Z₀))).mp hgen).symm
  have hH_val : H = 2 - (3 / 4) * (Real.log 3 / Real.log 2) := by
    dsimp only [H]; rw [binaryEntropyRateBits_def, hdpe_eq]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide), bernoulliQuarterLaw_real_zero,
      bernoulliQuarterLaw_real_one, Real.negMulLog, Real.negMulLog]
    have hlog34 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have hlog14 : Real.log (1 / 4) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast; ring
    rw [hlog34, hlog14]; field_simp [(Real.log_pos one_lt_two).ne']; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog32_lt_2 : Real.log 3 / Real.log 2 < 2 := by
    rw [div_lt_iff₀ hlog2_pos]
    have hlt := Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow] at hlt; push_cast at hlt; linarith
  have hlog32_gt_32 : 3 / 2 < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    have hlt := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow, Real.log_pow] at hlt; push_cast at hlt; linarith
  have hH_gt : 1 / 2 < H := by rw [hH_val]; linarith
  have hH_lt : H < 7 / 8 := by rw [hH_val]; linarith
  have hRc_lt : R_c < 1 - H := by dsimp [R_c]; linarith
  exact ⟨hErg, hZ₀, by linarith, by linarith, hRc_lt, by dsimp [R_c, δ]; linarith,
    tendsto_fullGrand_stationaryErgodic_error_zero hErg hZ₀ (by norm_num [R_c]) hRc_lt,
    tendsto_abandonedGrand_guessworkThreshold_error_zero hErg hZ₀ (by norm_num [R_c]) hRc_lt
      (by norm_num [δ])⟩

end NonVacuityWitness

end Papers.arxiv_2608_04068
