module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guodong Sun, Samir M. Perlaza, Philippe
   Mary, Jean-Marie Gorce, "VLSF Decoding with Reliability Guarantees over Correlated
   Noncoherent Fading Channels", arXiv:2604.16062 (v1), https://arxiv.org/abs/2604.16062.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import «Papers».arxiv_2604_16062.ChannelModel

/-!
# Random-Coding Ensemble, Threshold-Based VLSF Decoding Rule, and Theorem 1

This module formalizes the random-coding ensemble, threshold-based Variable-Length Stop-Feedback
(VLSF) decoding rule, and the abstract-space proof of Theorem 1 (`\label{thm:threshold_based_rule}`)
from Section 2 (`\label{sec:model}`) of `arXiv:2604.16062v1`:

1. **Random-coding ensemble and sequence prefixes**:
   the prefix map $x^\infty \mapsto x^n = (x_1, \dots, x_n) \in \mathbb{R}^n$, the i.i.d. block
   input measure $P_{X^n} = \prod_{k=1}^n P_X$ on `EuclideanSpace ℝ (Fin n)`, the infinite
   i.i.d. codeword law $P_X^\infty = \prod_{k=1}^\infty P_X$ on $\mathbb{N} \to \mathbb{R}$,
   the random codebook law $\prod_{m=1}^M P_X^\infty$ on `Codebook M`, and projectivity
   `(codewordMeasure P_X).map (seqPrefix n) = inputPrefixMeasure P_X n`.
2. **Threshold-based VLSF stopping time and unique-crossing decoder**:
   the stopping time
   $$\tau = \inf\big\{n \in \mathbb{N}_{>0} : \exists \bar{m} \in \{1, \dots, M\},\;
     \imath(x_{\bar{m}}^n; y^n) \ge \gamma\big\}$$
   and the decoder $\hat{W}$ that outputs $\mathrm{some}\,\bar{m}$ if $\bar{m}$ is the unique
   codeword crossing $\gamma$ at time $\tau < \infty$, and declares an error (`none`) otherwise,
   together with score-generalized VLSF stopping and decoding rules for computable lower-bound
   metrics $g_n(x^n; y^n) \le \imath(x^n; y^n)$.
3. **Theorem 1 (`\label{thm:threshold_based_rule}`)**:
   for any $\epsilon > 0$, $M \in \mathbb{N}_{>0}$, and threshold
   $\gamma \ge \log \frac{M - 1}{\epsilon}$, the threshold-based VLSF decoding rule satisfies
   $$\mathbb{P}[\tau < \infty \wedge \hat{W} \ne \mathrm{some}\, m] \le (M - 1) e^{-\gamma} \le
     \epsilon,$$
   proved via the exponential change-of-measure identity between the product law
   $P_{X^n} \otimes P_{Y^n}$ of an untransmitted codeword $\bar{m} \ne W$ and the joint channel
   law $P_{X^n, Y^n}$ on the pairwise disjoint single-codeword first-crossing events.
   Instantiation on the canonical VLSF random-coding and uniform-message probability spaces is
   developed in `Papers/arxiv-2604.16062/VLSFSampleSpace.lean`.

## Main declarations

* `Papers.«arxiv-2604.16062».seqPrefix`, `Papers.«arxiv-2604.16062».vecPrefix`,
  `Papers.«arxiv-2604.16062».inputPrefixMeasure`, `Papers.«arxiv-2604.16062».codewordMeasure`,
  `Papers.«arxiv-2604.16062».Codebook`, `Papers.«arxiv-2604.16062».codebookMeasure`,
  `Papers.«arxiv-2604.16062».codewordMeasure_map_seqPrefix`: random-coding ensemble and prefix
  projectivity.
* `Papers.«arxiv-2604.16062».vlsfStoppingSet`, `Papers.«arxiv-2604.16062».vlsfStoppingTime`,
  `Papers.«arxiv-2604.16062».vlsfActiveCodewords`, `Papers.«arxiv-2604.16062».vlsfDecoderAtTime`,
  `Papers.«arxiv-2604.16062».vlsfDecodedMessage`: VLSF stopping time $\tau$ and decoded message
  $\hat{W}$.
* `Papers.«arxiv-2604.16062».vlsfScoreStoppingSet`,
  `Papers.«arxiv-2604.16062».vlsfScoreStoppingTime`,
  `Papers.«arxiv-2604.16062».vlsfScoreDecodedMessage`: score-generalized VLSF stopping rule and
  decoder for arbitrary lower-bound metrics.
* `Papers.«arxiv-2604.16062».singleCodewordFirstCrossingSet`,
  `Papers.«arxiv-2604.16062».codewordFirstCrossingEvent`,
  `Papers.«arxiv-2604.16062».pairwise_disjoint_codewordFirstCrossingEvent`,
  `Papers.«arxiv-2604.16062».prefix_measure_prod_le_exp_neg_mul_joint`,
  `Papers.«arxiv-2604.16062».vlsf_score_falseAlarm_prob_le_exp_neg`,
  `Papers.«arxiv-2604.16062».vlsf_score_stopping_error_prob_le`,
  `Papers.«arxiv-2604.16062».vlsf_stopping_error_prob_le`,
  `Papers.«arxiv-2604.16062».vlsf_error_prob_le_of_ae_finite`: change-of-measure false-alarm
  bound and **Theorem 1** (`\label{thm:threshold_based_rule}`).

## Source correspondence

* `\label{sec:model}` and `\label{thm:threshold_based_rule}` in
  `2_VLSF_decoder.tex`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_16062

/-! ### 1. Random-coding ensemble and prefix measures -/

section RandomCodingEnsemble

/-- Prefix $x^n = (x_1, \dots, x_n) \in \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) extracted from
an infinite sequence $x^\infty : \mathbb{N} \to \mathbb{R}$. -/
def seqPrefix (n : ℕ) (x : ℕ → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ x (i : ℕ))

/-- Coordinatewise evaluation of `seqPrefix`. -/
@[simp, grind =]
theorem seqPrefix_apply (n : ℕ) (x : ℕ → ℝ) (i : Fin n) :
    seqPrefix n x i = x (i : ℕ) :=
  rfl

/-- Measurability of `seqPrefix n`. -/
@[fun_prop]
theorem measurable_seqPrefix (n : ℕ) :
    Measurable (seqPrefix n) := by
  have hcont : Continuous (seqPrefix n) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (continuous_pi fun i : Fin n ↦ continuous_apply (i : ℕ))
  exact hcont.measurable

/-- Prefix truncation $v^k \in \mathbb{R}^k$ of a finite vector $v^n \in \mathbb{R}^n$ for
$k \le n$. -/
def vecPrefix {n : ℕ} (k : ℕ) (hk : k ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ v ⟨(i : ℕ), lt_of_lt_of_le i.isLt hk⟩)

/-- Coordinatewise evaluation of `vecPrefix`. -/
@[simp, grind =]
theorem vecPrefix_apply {n : ℕ} (k : ℕ) (hk : k ≤ n) (v : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    vecPrefix k hk v i = v ⟨(i : ℕ), lt_of_lt_of_le i.isLt hk⟩ :=
  rfl

/-- Truncating `seqPrefix n x` to length $k \le n$ recovers `seqPrefix k x`. -/
@[simp]
theorem vecPrefix_seqPrefix {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : ℕ → ℝ) :
    vecPrefix k hk (seqPrefix n x) = seqPrefix k x := by
  ext i
  rfl

/-- Continuity of `vecPrefix k hk`. -/
@[fun_prop]
theorem continuous_vecPrefix {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Continuous (vecPrefix k hk) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp
    (continuous_pi fun i : Fin k ↦
      (EuclideanSpace.proj (⟨(i : ℕ), lt_of_lt_of_le i.isLt hk⟩ : Fin n)).continuous)

/-- Measurability of `vecPrefix k hk`. -/
@[fun_prop]
theorem measurable_vecPrefix {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Measurable (vecPrefix k hk) :=
  (continuous_vecPrefix k hk).measurable

/-- Product input distribution $P_{X^n} = \prod_{k=1}^n P_X$ on `EuclideanSpace ℝ (Fin n)`
induced by a single-letter input distribution $P_X$ on $\mathbb{R}$. -/
def inputPrefixMeasure (P_X : Measure ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ P_X).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))

/-- If $P_X$ is a probability measure on $\mathbb{R}$, then $P_{X^n}$ is a probability measure on
$\mathbb{R}^n$. -/
instance isProbabilityMeasure_inputPrefixMeasure (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (n : ℕ) : IsProbabilityMeasure (inputPrefixMeasure P_X n) := by
  refine ⟨?_⟩
  rw [inputPrefixMeasure,
    Measure.map_apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Infinite product measure $P_X^\infty = \prod_{k=1}^\infty P_X$ on $\mathbb{N} \to \mathbb{R}$
governing each random codeword $x^\infty_m$. -/
def codewordMeasure (P_X : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ P_X

/-- `codewordMeasure P_X` is a probability measure when $P_X$ is a probability measure. -/
instance isProbabilityMeasure_codewordMeasure (P_X : Measure ℝ) [IsProbabilityMeasure P_X] :
    IsProbabilityMeasure (codewordMeasure P_X) := by
  rw [codewordMeasure]
  infer_instance

/-- A VLSF codebook $\mathcal{C} = \{x^\infty_m : m \in \{1, \dots, M\}\}$ of size $M$, modeled as
a family of $M$ infinite input sequences `Fin M → ℕ → ℝ`. -/
abbrev Codebook (M : ℕ) : Type :=
  Fin M → ℕ → ℝ

/-- Product measure $\prod_{m=1}^M P_X^\infty$ on `Codebook M` under which the $M$ codewords
$x^\infty_1, \dots, x^\infty_M$ are drawn independently according to $P_X^\infty$. -/
def codebookMeasure (M : ℕ) (P_X : Measure ℝ) : Measure (Codebook M) :=
  Measure.pi fun _ : Fin M ↦ codewordMeasure P_X

/-- `codebookMeasure M P_X` is a probability measure when $P_X$ is a probability measure. -/
instance isProbabilityMeasure_codebookMeasure (M : ℕ) (P_X : Measure ℝ)
    [IsProbabilityMeasure P_X] :
    IsProbabilityMeasure (codebookMeasure M P_X) := by
  rw [codebookMeasure]
  infer_instance

/-- **Prefix projectivity of `codewordMeasure`**:
under $P_X^\infty = \prod_{k=1}^\infty P_X$, the length-$n$ prefix `seqPrefix n` has distribution
$P_{X^n} = \prod_{k=1}^n P_X$ (`inputPrefixMeasure P_X n`). -/
theorem codewordMeasure_map_seqPrefix (P_X : Measure ℝ) [IsProbabilityMeasure P_X] (n : ℕ) :
    (codewordMeasure P_X).map (seqPrefix n) = inputPrefixMeasure P_X n := by
  have hcomp : seqPrefix n =
      ⇑(MeasurableEquiv.toLp 2 (Fin n → ℝ)) ∘ fun (x : ℕ → ℝ) (i : Fin n) ↦ x (i : ℕ) := by
    ext x i
    rfl
  have hm_proj : Measurable fun (x : ℕ → ℝ) (i : Fin n) ↦ x (i : ℕ) :=
    Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)
  rw [hcomp, inputPrefixMeasure,
    ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable hm_proj]
  congr 1
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hm_proj (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set ℝ := fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ
  have hpre : (fun (x : ℕ → ℝ) (i : Fin n) ↦ x (i : ℕ)) ⁻¹' Set.univ.pi s =
      (Finset.range n : Set ℕ).pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.mem_range, t]
    refine ⟨fun h k hk ↦ ?_, fun h ⟨k, hk⟩ ↦ ?_⟩
    · rw [dite_eq_left hk]
      exact h ⟨k, hk⟩
    · have hk' := h k hk
      rwa [dite_eq_left hk] at hk'
  have ht : ∀ k ∈ Finset.range n, MeasurableSet (t k) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    dsimp [t]
    rw [dite_eq_left hk']
    exact hs ⟨k, hk'⟩
  rw [hpre, codewordMeasure, Measure.infinitePi_pi _ ht, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp [t]
  rw [ite_eq_left i.isLt]

end RandomCodingEnsemble

/-! ### 2. Threshold-based VLSF stopping time and unique-crossing decoding rule -/

section VLSFRule

/-- Set of positive blocklengths $n \in \mathbb{N}_{>0}$ at which at least one codeword
$\bar{m} \in \mathrm{Fin}\, M$ crosses the threshold $\gamma$ under a sequence of score functions
`score n : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`. -/
def vlsfScoreStoppingSet {M : ℕ}
    (score : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (c : Codebook M) (y : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ m : Fin M, γ ≤ score n (seqPrefix n (c m)) (seqPrefix n y)}

/-- Score-based VLSF stopping time $\tau \in \mathbb{N}_\infty$ (`ENat`), equal to the infimum of
all $n \in \mathbb{N}_{>0}$ where some codeword crosses $\gamma$ (and $\top = \infty$ if no
codeword ever crosses $\gamma$). -/
def vlsfScoreStoppingTime {M : ℕ}
    (score : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (c : Codebook M) (y : ℕ → ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' vlsfScoreStoppingSet score γ c y)

/-- Set of codewords $\bar{m} \in \mathrm{Fin}\, M$ whose score at blocklength $n$ is at least
$\gamma$. -/
def vlsfScoreActiveCodewords {M : ℕ}
    (score : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (c : Codebook M) (y : ℕ → ℝ) (n : ℕ) : Set (Fin M) :=
  {m : Fin M | γ ≤ score n (seqPrefix n (c m)) (seqPrefix n y)}

/-- Unique-crossing VLSF decoder at finite blocklength $n$: returns `some m` if $m$ is the unique
codeword with `score n (seqPrefix n (c m)) (seqPrefix n y) ≥ γ`, and `none` (declaring an error)
otherwise. -/
def vlsfScoreDecoderAtTime {M : ℕ}
    (score : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (c : Codebook M) (y : ℕ → ℝ) (n : ℕ) : Option (Fin M) := by
  classical
  exact if h : ∃! m : Fin M, m ∈ vlsfScoreActiveCodewords score γ c y n then
    some h.choose
  else
    none

/-- Score-based VLSF decoded message $\hat{W} \in \mathrm{Option}\,(\mathrm{Fin}\, M)$ at the
stopping time $\tau$: outputs `vlsfScoreDecoderAtTime score γ c y n` when $\tau = n < \infty$, and
`none` (declaring an error) if $\tau = \infty$. -/
def vlsfScoreDecodedMessage {M : ℕ}
    (score : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (c : Codebook M) (y : ℕ → ℝ) : Option (Fin M) :=
  match vlsfScoreStoppingTime score γ c y with
  | (n : ℕ) => vlsfScoreDecoderAtTime score γ c y n
  | ⊤ => none

/-- Information-density VLSF score family $\imath(x^n; y^n)$ at blocklength $n$ under single-letter
input distribution $P_X$. -/
def vlsfInfoMetric (P_X : Measure ℝ) (ρ σ_z : ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
  infoDensity (inputPrefixMeasure P_X n) ρ σ_z

/-- Set of positive blocklengths $n \in \mathbb{N}_{>0}$ at which at least one codeword
$\bar{m} \in \mathrm{Fin}\, M$ satisfies $\imath(x_{\bar{m}}^n; y^n) \ge \gamma$. -/
def vlsfStoppingSet {M : ℕ} (P_X : Measure ℝ) (ρ σ_z γ : ℝ)
    (c : Codebook M) (y : ℕ → ℝ) : Set ℕ :=
  vlsfScoreStoppingSet (vlsfInfoMetric P_X ρ σ_z) γ c y

/-- Definitional unfolding of `vlsfStoppingSet`. -/
theorem vlsfStoppingSet_def {M : ℕ} (P_X : Measure ℝ) (ρ σ_z γ : ℝ)
    (c : Codebook M) (y : ℕ → ℝ) :
    vlsfStoppingSet P_X ρ σ_z γ c y =
      {n : ℕ | 0 < n ∧ ∃ m : Fin M,
        γ ≤ infoDensity (inputPrefixMeasure P_X n) ρ σ_z
          (seqPrefix n (c m)) (seqPrefix n y)} :=
  rfl

/-- VLSF stopping time
$\tau = \inf\{n \in \mathbb{N}_{>0} : \exists \bar{m} \in \{1, \dots, M\},\;
\imath(x_{\bar{m}}^n; y^n) \ge \gamma\} \in \mathbb{N}_\infty$. -/
def vlsfStoppingTime {M : ℕ} (P_X : Measure ℝ) (ρ σ_z γ : ℝ)
    (c : Codebook M) (y : ℕ → ℝ) : ℕ∞ :=
  vlsfScoreStoppingTime (vlsfInfoMetric P_X ρ σ_z) γ c y

/-- Definitional unfolding of `vlsfStoppingTime`. -/
theorem vlsfStoppingTime_def {M : ℕ} (P_X : Measure ℝ) (ρ σ_z γ : ℝ)
    (c : Codebook M) (y : ℕ → ℝ) :
    vlsfStoppingTime P_X ρ σ_z γ c y =
      sInf ((Nat.cast : ℕ → ℕ∞) '' vlsfStoppingSet P_X ρ σ_z γ c y) :=
  rfl

/-- Active codewords $\bar{m} \in \mathrm{Fin}\, M$ satisfying $\imath(x_{\bar{m}}^n; y^n) \ge
\gamma$ at blocklength $n$. -/
def vlsfActiveCodewords {M : ℕ} (P_X : Measure ℝ) (ρ σ_z γ : ℝ)
    (c : Codebook M) (y : ℕ → ℝ) (n : ℕ) : Set (Fin M) :=
  vlsfScoreActiveCodewords (vlsfInfoMetric P_X ρ σ_z) γ c y n

/-- Unique-crossing VLSF decoder at blocklength $n$ for the information density $\imath$. -/
def vlsfDecoderAtTime {M : ℕ} (P_X : Measure ℝ) (ρ σ_z γ : ℝ)
    (c : Codebook M) (y : ℕ → ℝ) (n : ℕ) : Option (Fin M) :=
  vlsfScoreDecoderAtTime (vlsfInfoMetric P_X ρ σ_z) γ c y n

/-- VLSF decoded message $\hat{W} \in \mathrm{Option}\,(\mathrm{Fin}\, M)$ at the stopping time
$\tau$. -/
def vlsfDecodedMessage {M : ℕ} (P_X : Measure ℝ) (ρ σ_z γ : ℝ)
    (c : Codebook M) (y : ℕ → ℝ) : Option (Fin M) :=
  vlsfScoreDecodedMessage (vlsfInfoMetric P_X ρ σ_z) γ c y

/-- Characterization of a finite stopping time $\tau = n$: $n \in \mathbb{N}_{>0}$ is in the
stopping set and no $k < n$ is in the stopping set. -/
theorem vlsfScoreStoppingTime_eq_coe_iff {M : ℕ}
    (score : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (c : Codebook M) (y : ℕ → ℝ) (n : ℕ) :
    vlsfScoreStoppingTime score γ c y = (n : ℕ∞) ↔
      n ∈ vlsfScoreStoppingSet score γ c y ∧
        ∀ k < n, k ∉ vlsfScoreStoppingSet score γ c y := by
  rw [vlsfScoreStoppingTime]
  set S := vlsfScoreStoppingSet score γ c y
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra hmt
      rw [Set.not_nonempty_iff_eq_empty] at hmt
      simp [hmt] at h
    have hinf : sInf ((Nat.cast : ℕ → ℕ∞) '' S) = ((sInf S : ℕ) : ℕ∞) := by
      apply le_antisymm
      · exact sInf_le ⟨sInf S, Nat.sInf_mem hne, rfl⟩
      · refine le_sInf ?_
        rintro _ ⟨k, hk, rfl⟩
        exact Nat.cast_le.mpr (Nat.sInf_le hk)
    rw [hinf, Nat.cast_inj] at h
    subst h
    exact ⟨Nat.sInf_mem hne, fun k hk hkS ↦ not_le_of_gt hk (Nat.sInf_le hkS)⟩
  · rintro ⟨hnS, hmin⟩
    apply le_antisymm
    · exact sInf_le ⟨n, hnS, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨k, hkS, rfl⟩
      rw [Nat.cast_le]
      by_contra hlt
      exact hmin k (lt_of_not_ge hlt) hkS

/-- Specialization of `vlsfScoreStoppingTime_eq_coe_iff` to `vlsfStoppingTime`. -/
theorem vlsfStoppingTime_eq_coe_iff {M : ℕ} (P_X : Measure ℝ) (ρ σ_z γ : ℝ)
    (c : Codebook M) (y : ℕ → ℝ) (n : ℕ) :
    vlsfStoppingTime P_X ρ σ_z γ c y = (n : ℕ∞) ↔
      n ∈ vlsfStoppingSet P_X ρ σ_z γ c y ∧
        ∀ k < n, k ∉ vlsfStoppingSet P_X ρ σ_z γ c y :=
  vlsfScoreStoppingTime_eq_coe_iff (vlsfInfoMetric P_X ρ σ_z) γ c y n

/-- If some positive blocklength $n$ belongs to `vlsfScoreStoppingSet`, then the stopping time
`vlsfScoreStoppingTime` is strictly less than $\top$. -/
theorem vlsfScoreStoppingTime_lt_top_of_mem {M : ℕ}
    (score : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (c : Codebook M) (y : ℕ → ℝ) {n : ℕ}
    (hn : n ∈ vlsfScoreStoppingSet score γ c y) :
    vlsfScoreStoppingTime score γ c y < ⊤ := by
  have hle : vlsfScoreStoppingTime score γ c y ≤ (n : ℕ∞) :=
    sInf_le ⟨n, hn, rfl⟩
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top n)

/-- **Key VLSF error decomposition lemma**:
if the VLSF decoder stops at some finite time $\tau < \infty$ and does not output the transmitted
message $m$ (`vlsfScoreDecodedMessage score γ c y ≠ some m`), then at the stopping time $n = \tau$
there exists an incorrect codeword $\bar{m} \ne m$ whose score at blocklength $n$ is at least
$\gamma$. -/
theorem exists_wrong_crossing_of_score_stopping_error {M : ℕ}
    (score : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (c : Codebook M) (y : ℕ → ℝ) (m : Fin M)
    (hfin : vlsfScoreStoppingTime score γ c y < ⊤)
    (herr : vlsfScoreDecodedMessage score γ c y ≠ some m) :
    ∃ m' : Fin M, m' ≠ m ∧ ∃ n : ℕ, 0 < n ∧
      vlsfScoreStoppingTime score γ c y = (n : ℕ∞) ∧
      γ ≤ score n (seqPrefix n (c m')) (seqPrefix n y) := by
  classical
  rcases ENat.ne_top_iff_exists.mp hfin.ne with ⟨n, hn⟩
  have hdec : vlsfScoreDecodedMessage score γ c y = vlsfScoreDecoderAtTime score γ c y n := by
    simp [vlsfScoreDecodedMessage, ← hn]
  rw [hdec] at herr
  have hmem := (vlsfScoreStoppingTime_eq_coe_iff score γ c y n).mp hn.symm
  rcases hmem.1 with ⟨hn_pos, m₀, hm₀⟩
  by_cases hm₀_eq : m₀ = m
  · subst hm₀_eq
    have hnot_uniq : ¬ (∃! m' : Fin M, m' ∈ vlsfScoreActiveCodewords score γ c y n) := by
      intro huniq
      apply herr
      rw [vlsfScoreDecoderAtTime, dite_eq_left huniq]
      congr 1
      exact huniq.unique huniq.choose_spec.1 hm₀
    have hex_other : ∃ m' : Fin M, m' ≠ m₀ ∧ m' ∈ vlsfScoreActiveCodewords score γ c y n := by
      by_contra hall
      push Not at hall
      apply hnot_uniq
      refine ⟨m₀, hm₀, fun m' hm' ↦ ?_⟩
      by_contra hne
      exact hall m' hne hm'
    rcases hex_other with ⟨m', hm'_ne, hm'_act⟩
    exact ⟨m', hm'_ne, n, hn_pos, hn.symm, hm'_act⟩
  · exact ⟨m₀, hm₀_eq, n, hn_pos, hn.symm, hm₀⟩

/-- Specialization of `exists_wrong_crossing_of_score_stopping_error` to `vlsfStoppingTime` and
`vlsfDecodedMessage`. -/
theorem exists_wrong_crossing_of_stopping_error {M : ℕ} (P_X : Measure ℝ) (ρ σ_z γ : ℝ)
    (c : Codebook M) (y : ℕ → ℝ) (m : Fin M)
    (hfin : vlsfStoppingTime P_X ρ σ_z γ c y < ⊤)
    (herr : vlsfDecodedMessage P_X ρ σ_z γ c y ≠ some m) :
    ∃ m' : Fin M, m' ≠ m ∧ ∃ n : ℕ, 0 < n ∧
      vlsfStoppingTime P_X ρ σ_z γ c y = (n : ℕ∞) ∧
      γ ≤ infoDensity (inputPrefixMeasure P_X n) ρ σ_z
        (seqPrefix n (c m')) (seqPrefix n y) :=
  exists_wrong_crossing_of_score_stopping_error (vlsfInfoMetric P_X ρ σ_z) γ c y m hfin herr

end VLSFRule

/-! ### 3. Single-codeword first-crossing events and Theorem 1 -/

section Theorem1

/-- Single-codeword first-crossing subset of $\mathbb{R}^n \times \mathbb{R}^n$ at blocklength
$n > 0$: pairs $(x^n, y^n)$ such that `score n x^n y^n ≥ γ` and for every $1 \le k < n$,
`score k x^k y^k < γ`. -/
def singleCodewordFirstCrossingSet
    (score : (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (γ : ℝ) (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | 0 < n ∧ γ ≤ score n p.1 p.2 ∧
    ∀ k : Fin n, 0 < (k : ℕ) →
      score (k : ℕ) (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.1)
        (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.2) < γ}

/-- Every pair $(x^n, y^n) \in \mathrm{singleCodewordFirstCrossingSet}$ satisfies
`γ ≤ score n x^n y^n`. -/
theorem score_ge_of_mem_singleCodewordFirstCrossingSet
    (score : (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (γ : ℝ) (n : ℕ) {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ singleCodewordFirstCrossingSet score γ n) :
    γ ≤ score n p.1 p.2 :=
  hp.2.1

/-- Measurability of `singleCodewordFirstCrossingSet score γ n` when each `score k` is jointly
measurable. -/
theorem measurableSet_singleCodewordFirstCrossingSet
    (score : (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (hscore : ∀ k : ℕ,
      Measurable fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ score k p.1 p.2)
    (γ : ℝ) (n : ℕ) :
    MeasurableSet (singleCodewordFirstCrossingSet score γ n) := by
  have h1 : MeasurableSet
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | 0 < n} :=
    MeasurableSet.const (0 < n)
  have h2 : MeasurableSet
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | γ ≤ score n p.1 p.2} :=
    measurableSet_Ici.preimage (hscore n)
  have h3 : MeasurableSet
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        ∀ k : Fin n, 0 < (k : ℕ) →
          score (k : ℕ) (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.1)
            (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.2) < γ} := by
    have heq : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        ∀ k : Fin n, 0 < (k : ℕ) →
          score (k : ℕ) (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.1)
            (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.2) < γ} =
        ⋂ k : Fin n, ⋂ (_ : 0 < (k : ℕ)),
          {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            score (k : ℕ) (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.1)
              (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.2) < γ} := by
      ext p
      simp
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
    have htrunc : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.1,
          vecPrefix (k : ℕ) (le_of_lt k.isLt) p.2) :=
      ((continuous_vecPrefix (k : ℕ) (le_of_lt k.isLt)).comp continuous_fst).prodMk
        ((continuous_vecPrefix (k : ℕ) (le_of_lt k.isLt)).comp continuous_snd) |>.measurable
    have hcomp : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        score (k : ℕ) (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.1)
          (vecPrefix (k : ℕ) (le_of_lt k.isLt) p.2) := by
      simpa only [Function.comp_def] using (hscore (k : ℕ)).comp htrunc
    exact measurableSet_Iio.preimage hcomp
  exact h1.inter (h2.inter h3)

/-- Single-codeword first-crossing event on a probability space $\Omega$ at blocklength $n$ for
codeword $m' \in \mathrm{Fin}\, M$. -/
def codewordFirstCrossingEvent {Ω : Type*} {M : ℕ}
    (C : Ω → Codebook M) (Y : Ω → ℕ → ℝ)
    (score : (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (γ : ℝ) (m' : Fin M) (n : ℕ) : Set Ω :=
  (fun ω ↦ (seqPrefix n (C ω m'), seqPrefix n (Y ω))) ⁻¹'
    singleCodewordFirstCrossingSet score γ n

/-- Explicit membership characterization of `codewordFirstCrossingEvent`. -/
theorem mem_codewordFirstCrossingEvent_iff {Ω : Type*} {M : ℕ}
    (C : Ω → Codebook M) (Y : Ω → ℕ → ℝ)
    (score : (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (γ : ℝ) (m' : Fin M) (n : ℕ) (ω : Ω) :
    ω ∈ codewordFirstCrossingEvent C Y score γ m' n ↔
      0 < n ∧ γ ≤ score n (seqPrefix n (C ω m')) (seqPrefix n (Y ω)) ∧
        ∀ k : Fin n, 0 < (k : ℕ) →
          score (k : ℕ) (seqPrefix (k : ℕ) (C ω m')) (seqPrefix (k : ℕ) (Y ω)) < γ := by
  simp [codewordFirstCrossingEvent, singleCodewordFirstCrossingSet]

/-- If codeword $m'$ crosses $\gamma$ at some positive blocklength $n_0 > 0$, then $\omega$ belongs
to `codewordFirstCrossingEvent C Y score γ m' n` for a unique first crossing time $n > 0$. -/
theorem exists_mem_codewordFirstCrossingEvent {Ω : Type*} {M : ℕ}
    (C : Ω → Codebook M) (Y : Ω → ℕ → ℝ)
    (score : (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (γ : ℝ) (m' : Fin M) (ω : Ω) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hcross : γ ≤ score n₀ (seqPrefix n₀ (C ω m')) (seqPrefix n₀ (Y ω))) :
    ∃ n : ℕ, ω ∈ codewordFirstCrossingEvent C Y score γ m' n := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ γ ≤ score n (seqPrefix n (C ω m')) (seqPrefix n (Y ω)) :=
    ⟨n₀, hn₀, hcross⟩
  refine ⟨Nat.find hex, ?_⟩
  rw [mem_codewordFirstCrossingEvent_iff]
  refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk_pos ↦ ?_⟩
  have hnot := Nat.find_min hex k.isLt
  push Not at hnot
  exact hnot hk_pos

/-- For any fixed codeword $m' \in \mathrm{Fin}\, M$, the first-crossing events
`(codewordFirstCrossingEvent C Y score γ m' n)_{n : ℕ}` are pairwise disjoint across $n$. -/
theorem pairwise_disjoint_codewordFirstCrossingEvent {Ω : Type*} {M : ℕ}
    (C : Ω → Codebook M) (Y : Ω → ℕ → ℝ)
    (score : (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (γ : ℝ) (m' : Fin M) :
    Pairwise (Disjoint on fun n : ℕ ↦ codewordFirstCrossingEvent C Y score γ m' n) := by
  intro n₁ n₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rw [mem_codewordFirstCrossingEvent_iff] at h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := h₂.2.2 ⟨n₁, hlt⟩ h₁.1
    exact not_lt_of_ge h₁.2.1 hlt'
  · have hgt' := h₁.2.2 ⟨n₂, hgt⟩ h₂.1
    exact not_lt_of_ge h₂.2.1 hgt'

/-- Measurability of `codewordFirstCrossingEvent C Y score γ m' n`. -/
theorem measurableSet_codewordFirstCrossingEvent {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {C : Ω → Codebook M} {Y : Ω → ℕ → ℝ}
    (hC : Measurable C) (hY : Measurable Y)
    (score : (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (hscore : ∀ k : ℕ,
      Measurable fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ score k p.1 p.2)
    (γ : ℝ) (m' : Fin M) (n : ℕ) :
    MeasurableSet (codewordFirstCrossingEvent C Y score γ m' n) := by
  have hmap : Measurable fun ω : Ω ↦ (seqPrefix n (C ω m'), seqPrefix n (Y ω)) :=
    ((measurable_seqPrefix n).comp ((measurable_pi_apply m').comp hC)).prodMk
      ((measurable_seqPrefix n).comp hY)
  exact (measurableSet_singleCodewordFirstCrossingSet score hscore γ n).preimage hmap

/-- **Exponential change-of-measure inequality for VLSF threshold crossing**:
for any measurable set $B \subseteq \mathbb{R}^n \times \mathbb{R}^n$ on which
$\imath(x^n; y^n) \ge \gamma$,
$$(P_{X^n} \otimes P_{Y^n})(B) \le e^{-\gamma} \int^{-} x^n,\,
  P_{Y^n \mid X^n = x^n}(\{y^n : (x^n, y^n) \in B\})\,\mathrm{d}P_{X^n}(x^n).$$ -/
theorem prefix_measure_prod_le_exp_neg_mul_joint {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Xn]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0) (γ : ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B)
    (hγ : ∀ p ∈ B, γ ≤ infoDensity P_Xn ρ σ_z p.1 p.2) :
    (P_Xn.prod (marginalOutputMeasure P_Xn ρ σ_z)) B ≤
      ENNReal.ofReal (Real.exp (-γ)) *
        ∫⁻ x, condOutputGivenInput ρ σ_z x (Prod.mk x ⁻¹' B) ∂P_Xn := by
  have : IsProbabilityMeasure (marginalOutputMeasure P_Xn ρ σ_z) :=
    isProbabilityMeasure_marginalOutputMeasure P_Xn ρ hσ
  rw [Measure.prod_apply hB, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  have hBx : MeasurableSet (Prod.mk x ⁻¹' B) :=
    measurable_prodMk_left hB
  rw [marginalOutputMeasure_def, withDensity_apply _ hBx,
    condOutputGivenInput_eq_withDensity hρ₀ hρ₁ hσ x, withDensity_apply _ hBx,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hBx fun y hy ↦ ?_
  have hinfo : γ ≤ infoDensity P_Xn ρ σ_z x y := hγ (x, y) hy
  have hden_nonneg := marginalOutputDensity_nonneg P_Xn ρ σ_z y
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_le : Real.exp γ ≤ Real.exp (infoDensity P_Xn ρ σ_z x y) :=
    Real.exp_le_exp.mpr hinfo
  have hprod : Real.exp γ * marginalOutputDensity P_Xn ρ σ_z y ≤
      condOutputDensityGivenInput ρ σ_z x y := by
    calc
      Real.exp γ * marginalOutputDensity P_Xn ρ σ_z y
          ≤ Real.exp (infoDensity P_Xn ρ σ_z x y) * marginalOutputDensity P_Xn ρ σ_z y :=
            mul_le_mul_of_nonneg_right hexp_le hden_nonneg
      _ = condOutputDensityGivenInput ρ σ_z x y :=
            exp_infoDensity_mul_marginalOutputDensity P_Xn hρ₀ hρ₁ hσ x y
  calc
    marginalOutputDensity P_Xn ρ σ_z y
        = Real.exp (-γ) * (Real.exp γ * marginalOutputDensity P_Xn ρ σ_z y) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-γ) * condOutputDensityGivenInput ρ σ_z x y :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)

/-- **Per-codeword false-alarm probability bound**:
for any measurable score family `score n x y ≤ infoDensity (inputPrefixMeasure P_X n) ρ σ_z x y`
and any untransmitted codeword $\bar{m} \ne m$, the total probability across all blocklengths
$n \in \mathbb{N}$ that $\bar{m}$ ever crosses $\gamma$ is at most $e^{-\gamma}$. -/
theorem vlsf_score_falseAlarm_prob_le_exp_neg {Ω : Type*} [MeasurableSpace Ω]
    (ℙ_Ω : Measure Ω) [IsProbabilityMeasure ℙ_Ω]
    (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    {M : ℕ} (C : Ω → Codebook M) (Y : Ω → ℕ → ℝ)
    (hC : Measurable C) (hY : Measurable Y)
    (score : (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (hscore_meas : ∀ k : ℕ,
      Measurable fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ score k p.1 p.2)
    (hscore_le : ∀ (k : ℕ) (x y : EuclideanSpace ℝ (Fin k)), 0 < k →
      score k x y ≤ infoDensity (inputPrefixMeasure P_X k) ρ σ_z x y)
    (m m' : Fin M) (γ : ℝ)
    (hjoint : ∀ (n : ℕ) {B : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))},
      0 < n → MeasurableSet B →
      ℙ_Ω ((fun ω ↦ (seqPrefix n (C ω m), seqPrefix n (Y ω))) ⁻¹' B) =
        ∫⁻ x, condOutputGivenInput ρ σ_z x (Prod.mk x ⁻¹' B) ∂(inputPrefixMeasure P_X n))
    (hprod : ∀ n : ℕ, 0 < n →
      ℙ_Ω.map (fun ω ↦ (seqPrefix n (C ω m'), seqPrefix n (Y ω))) =
        (inputPrefixMeasure P_X n).prod
          (marginalOutputMeasure (inputPrefixMeasure P_X n) ρ σ_z)) :
    ℙ_Ω (⋃ n : ℕ, codewordFirstCrossingEvent C Y score γ m' n) ≤
      ENNReal.ofReal (Real.exp (-γ)) := by
  have hstep : ∀ n : ℕ,
      ℙ_Ω (codewordFirstCrossingEvent C Y score γ m' n) ≤
        ENNReal.ofReal (Real.exp (-γ)) *
          ℙ_Ω (codewordFirstCrossingEvent C Y score γ m n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hemp : codewordFirstCrossingEvent C Y score γ m' 0 = ∅ := by
        ext ω
        simp [mem_codewordFirstCrossingEvent_iff]
      simp [hemp]
    · set B := singleCodewordFirstCrossingSet score γ n
      have hB : MeasurableSet B :=
        measurableSet_singleCodewordFirstCrossingSet score hscore_meas γ n
      have hmap_m' : Measurable fun ω : Ω ↦ (seqPrefix n (C ω m'), seqPrefix n (Y ω)) :=
        ((measurable_seqPrefix n).comp ((measurable_pi_apply m').comp hC)).prodMk
          ((measurable_seqPrefix n).comp hY)
      have hprob_m' : ℙ_Ω (codewordFirstCrossingEvent C Y score γ m' n) =
          ((inputPrefixMeasure P_X n).prod
            (marginalOutputMeasure (inputPrefixMeasure P_X n) ρ σ_z)) B := by
        rw [codewordFirstCrossingEvent, ← Measure.map_apply hmap_m' hB, hprod n hn]
      have hprob_m : ℙ_Ω (codewordFirstCrossingEvent C Y score γ m n) =
          ∫⁻ x, condOutputGivenInput ρ σ_z x (Prod.mk x ⁻¹' B) ∂(inputPrefixMeasure P_X n) :=
        hjoint n hn hB
      rw [hprob_m', hprob_m]
      refine prefix_measure_prod_le_exp_neg_mul_joint (inputPrefixMeasure P_X n)
        hρ₀ hρ₁ hσ γ hB fun p hp ↦ ?_
      exact (score_ge_of_mem_singleCodewordFirstCrossingSet score γ n hp).trans
        (hscore_le n p.1 p.2 hn)
  calc
    ℙ_Ω (⋃ n : ℕ, codewordFirstCrossingEvent C Y score γ m' n)
        ≤ ∑' n : ℕ, ℙ_Ω (codewordFirstCrossingEvent C Y score γ m' n) :=
          measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-γ)) *
          ℙ_Ω (codewordFirstCrossingEvent C Y score γ m n) :=
          tsum_le_tsum hstep
    _ = ENNReal.ofReal (Real.exp (-γ)) *
          ∑' n : ℕ, ℙ_Ω (codewordFirstCrossingEvent C Y score γ m n) :=
          ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (Real.exp (-γ)) *
          ℙ_Ω (⋃ n : ℕ, codewordFirstCrossingEvent C Y score γ m n) := by
          rw [measure_iUnion
            (pairwise_disjoint_codewordFirstCrossingEvent C Y score γ m)
            (fun n ↦ measurableSet_codewordFirstCrossingEvent hC hY score hscore_meas γ m n)]
    _ ≤ ENNReal.ofReal (Real.exp (-γ)) * 1 :=
          mul_le_mul_right prob_le_one _
    _ = ENNReal.ofReal (Real.exp (-γ)) := mul_one _

/-- **Score-Generalized Theorem 1 (VLSF Reliability Guarantee for Lower-Bound Metrics)**:
let $\epsilon > 0$, $M \in \mathbb{N}_{>0}$, and $\gamma \ge \log \frac{M - 1}{\epsilon}$. For any
jointly measurable score family `score n x y ≤ infoDensity (inputPrefixMeasure P_X n) ρ σ_z x y`,
the threshold-based VLSF decoding rule driven by `score` satisfies
$$\mathbb{P}\big[\tau < \infty \;\wedge\; \hat{W} \ne \mathrm{some}\, m\big]
  \le (M - 1) e^{-\gamma} \le \epsilon.$$ -/
theorem vlsf_score_stopping_error_prob_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ_Ω : Measure Ω) [IsProbabilityMeasure ℙ_Ω]
    (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    {M : ℕ} (hM : 0 < M) {ε γ : ℝ} (hε : 0 < ε)
    (hγ : Real.log (((M : ℝ) - 1) / ε) ≤ γ)
    (C : Ω → Codebook M) (Y : Ω → ℕ → ℝ)
    (hC : Measurable C) (hY : Measurable Y)
    (score : (k : ℕ) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (hscore_meas : ∀ k : ℕ,
      Measurable fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ score k p.1 p.2)
    (hscore_le : ∀ (k : ℕ) (x y : EuclideanSpace ℝ (Fin k)), 0 < k →
      score k x y ≤ infoDensity (inputPrefixMeasure P_X k) ρ σ_z x y)
    (m : Fin M)
    (hjoint : ∀ (n : ℕ) {B : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))},
      0 < n → MeasurableSet B →
      ℙ_Ω ((fun ω ↦ (seqPrefix n (C ω m), seqPrefix n (Y ω))) ⁻¹' B) =
        ∫⁻ x, condOutputGivenInput ρ σ_z x (Prod.mk x ⁻¹' B) ∂(inputPrefixMeasure P_X n))
    (hprod : ∀ (m' : Fin M), m' ≠ m → ∀ n : ℕ, 0 < n →
      ℙ_Ω.map (fun ω ↦ (seqPrefix n (C ω m'), seqPrefix n (Y ω))) =
        (inputPrefixMeasure P_X n).prod
          (marginalOutputMeasure (inputPrefixMeasure P_X n) ρ σ_z)) :
    ℙ_Ω {ω | vlsfScoreStoppingTime score γ (C ω) (Y ω) < ⊤ ∧
        vlsfScoreDecodedMessage score γ (C ω) (Y ω) ≠ some m} ≤
      ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ∧
    ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ≤ ENNReal.ofReal ε := by
  classical
  have hsub : {ω | vlsfScoreStoppingTime score γ (C ω) (Y ω) < ⊤ ∧
      vlsfScoreDecodedMessage score γ (C ω) (Y ω) ≠ some m} ⊆
      ⋃ m' ∈ (Finset.univ.erase m : Finset (Fin M)),
        ⋃ n : ℕ, codewordFirstCrossingEvent C Y score γ m' n := by
    rintro ω ⟨hfin, herr⟩
    rcases exists_wrong_crossing_of_score_stopping_error score γ (C ω) (Y ω) m hfin herr with
      ⟨m', hm'_ne, n₀, hn₀_pos, _, hcross⟩
    rcases exists_mem_codewordFirstCrossingEvent C Y score γ m' ω hn₀_pos hcross with ⟨n, hn⟩
    exact Set.mem_iUnion₂.mpr ⟨m', Finset.mem_erase.mpr ⟨hm'_ne, Finset.mem_univ m'⟩,
      Set.mem_iUnion.mpr ⟨n, hn⟩⟩
  have hcard : ((Finset.univ.erase m : Finset (Fin M)).card : ℝ) = (M : ℝ) - 1 := by
    have h1 : 1 ≤ M := hM
    simp [Finset.card_erase_of_mem (Finset.mem_univ m), Nat.cast_sub h1]
  have hM1_nonneg : 0 ≤ (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hprob :
      ℙ_Ω {ω | vlsfScoreStoppingTime score γ (C ω) (Y ω) < ⊤ ∧
          vlsfScoreDecodedMessage score γ (C ω) (Y ω) ≠ some m} ≤
        ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) := by
    calc
      ℙ_Ω {ω | vlsfScoreStoppingTime score γ (C ω) (Y ω) < ⊤ ∧
          vlsfScoreDecodedMessage score γ (C ω) (Y ω) ≠ some m}
          ≤ ℙ_Ω (⋃ m' ∈ (Finset.univ.erase m : Finset (Fin M)),
              ⋃ n : ℕ, codewordFirstCrossingEvent C Y score γ m' n) :=
            measure_mono hsub
      _ ≤ ∑ m' ∈ (Finset.univ.erase m : Finset (Fin M)),
            ℙ_Ω (⋃ n : ℕ, codewordFirstCrossingEvent C Y score γ m' n) :=
            measure_biUnion_finset_le _ _
      _ ≤ ∑ _m' ∈ (Finset.univ.erase m : Finset (Fin M)),
            ENNReal.ofReal (Real.exp (-γ)) := by
            refine Finset.sum_le_sum fun m' hm' ↦ ?_
            have hm'_ne : m' ≠ m := (Finset.mem_erase.mp hm').1
            exact vlsf_score_falseAlarm_prob_le_exp_neg ℙ_Ω P_X hρ₀ hρ₁ hσ C Y hC hY
              score hscore_meas hscore_le m m' γ hjoint (hprod m' hm'_ne)
      _ = ((Finset.univ.erase m : Finset (Fin M)).card : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-γ)) := by
            simp
      _ = ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) := by
            rw [ENNReal.ofReal_mul hM1_nonneg, ← hcard, ENNReal.ofReal_natCast]
  refine ⟨hprob, ENNReal.ofReal_le_ofReal ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with hM1 | hM2
  · have hM_real : (M : ℝ) - 1 = 0 := by
      have : (M : ℝ) = 1 := by exact_mod_cast hM1.symm
      linarith
    rw [hM_real, zero_mul]
    exact hε.le
  · have hM1_pos : 0 < (M : ℝ) - 1 := by
      have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM2
      linarith
    have hdiv_pos : 0 < ((M : ℝ) - 1) / ε := div_pos hM1_pos hε
    have hexp_γ : ((M : ℝ) - 1) / ε ≤ Real.exp γ := by
      rw [← Real.exp_log hdiv_pos]
      exact Real.exp_le_exp.mpr hγ
    calc
      ((M : ℝ) - 1) * Real.exp (-γ)
          = ((M : ℝ) - 1) / Real.exp γ := by
            rw [Real.exp_neg, div_eq_mul_inv]
      _ ≤ ((M : ℝ) - 1) / (((M : ℝ) - 1) / ε) :=
            div_le_div_of_nonneg_left hM1_pos.le hdiv_pos hexp_γ
      _ = ε := div_div_cancel₀ hM1_pos.ne'

/-- **Theorem 1 (`\label{thm:threshold_based_rule}`, VLSF Stopping-Error Reliability Guarantee)**:
let $\epsilon > 0$ and $M \in \mathbb{N}_{>0}$. For any threshold
$\gamma \ge \log \frac{M - 1}{\epsilon}$, the threshold-based VLSF decoding rule satisfies
$$\mathbb{P}\big[\tau < \infty \;\wedge\; \hat{W} \ne \mathrm{some}\, m\big]
  \le (M - 1) e^{-\gamma} \le \epsilon.$$ -/
theorem vlsf_stopping_error_prob_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ_Ω : Measure Ω) [IsProbabilityMeasure ℙ_Ω]
    (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    {M : ℕ} (hM : 0 < M) {ε γ : ℝ} (hε : 0 < ε)
    (hγ : Real.log (((M : ℝ) - 1) / ε) ≤ γ)
    (C : Ω → Codebook M) (Y : Ω → ℕ → ℝ)
    (hC : Measurable C) (hY : Measurable Y)
    (m : Fin M)
    (hjoint : ∀ (n : ℕ) {B : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))},
      0 < n → MeasurableSet B →
      ℙ_Ω ((fun ω ↦ (seqPrefix n (C ω m), seqPrefix n (Y ω))) ⁻¹' B) =
        ∫⁻ x, condOutputGivenInput ρ σ_z x (Prod.mk x ⁻¹' B) ∂(inputPrefixMeasure P_X n))
    (hprod : ∀ (m' : Fin M), m' ≠ m → ∀ n : ℕ, 0 < n →
      ℙ_Ω.map (fun ω ↦ (seqPrefix n (C ω m'), seqPrefix n (Y ω))) =
        (inputPrefixMeasure P_X n).prod
          (marginalOutputMeasure (inputPrefixMeasure P_X n) ρ σ_z)) :
    ℙ_Ω {ω | vlsfStoppingTime P_X ρ σ_z γ (C ω) (Y ω) < ⊤ ∧
        vlsfDecodedMessage P_X ρ σ_z γ (C ω) (Y ω) ≠ some m} ≤
      ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ∧
    ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ≤ ENNReal.ofReal ε :=
  vlsf_score_stopping_error_prob_le ℙ_Ω P_X hρ₀ hρ₁ hσ hM hε hγ C Y hC hY
    (vlsfInfoMetric P_X ρ σ_z)
    (fun k ↦ measurable_infoDensity_uncurry (inputPrefixMeasure P_X k) ρ σ_z)
    (fun _ _ _ _ ↦ le_rfl)
    m hjoint hprod

/-- **Theorem 1 (`\label{thm:threshold_based_rule}`, Total Decoding Error Probability Bound)**:
when the VLSF stopping time $\tau$ is almost surely finite ($\mathbb{P}[\tau < \infty] = 1$), for
any $\epsilon > 0$, $M \in \mathbb{N}_{>0}$, and $\gamma \ge \log \frac{M - 1}{\epsilon}$,
$$\mathbb{P}\big[\hat{W} \ne \mathrm{some}\, m\big] \le \epsilon.$$ -/
theorem vlsf_error_prob_le_of_ae_finite {Ω : Type*} [MeasurableSpace Ω]
    (ℙ_Ω : Measure Ω) [IsProbabilityMeasure ℙ_Ω]
    (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    {M : ℕ} (hM : 0 < M) {ε γ : ℝ} (hε : 0 < ε)
    (hγ : Real.log (((M : ℝ) - 1) / ε) ≤ γ)
    (C : Ω → Codebook M) (Y : Ω → ℕ → ℝ)
    (hC : Measurable C) (hY : Measurable Y)
    (m : Fin M)
    (hjoint : ∀ (n : ℕ) {B : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))},
      0 < n → MeasurableSet B →
      ℙ_Ω ((fun ω ↦ (seqPrefix n (C ω m), seqPrefix n (Y ω))) ⁻¹' B) =
        ∫⁻ x, condOutputGivenInput ρ σ_z x (Prod.mk x ⁻¹' B) ∂(inputPrefixMeasure P_X n))
    (hprod : ∀ (m' : Fin M), m' ≠ m → ∀ n : ℕ, 0 < n →
      ℙ_Ω.map (fun ω ↦ (seqPrefix n (C ω m'), seqPrefix n (Y ω))) =
        (inputPrefixMeasure P_X n).prod
          (marginalOutputMeasure (inputPrefixMeasure P_X n) ρ σ_z))
    (hfin : ∀ᵐ ω ∂ℙ_Ω, vlsfStoppingTime P_X ρ σ_z γ (C ω) (Y ω) < ⊤) :
    ℙ_Ω {ω | vlsfDecodedMessage P_X ρ σ_z γ (C ω) (Y ω) ≠ some m} ≤ ENNReal.ofReal ε := by
  have hbound := vlsf_stopping_error_prob_le ℙ_Ω P_X hρ₀ hρ₁ hσ hM hε hγ C Y hC hY m hjoint hprod
  have hae : ({ω | vlsfDecodedMessage P_X ρ σ_z γ (C ω) (Y ω) ≠ some m} : Set Ω) =ᵐ[ℙ_Ω]
      {ω | vlsfStoppingTime P_X ρ σ_z γ (C ω) (Y ω) < ⊤ ∧
        vlsfDecodedMessage P_X ρ σ_z γ (C ω) (Y ω) ≠ some m} := by
    filter_upwards [hfin] with ω hω
    exact ⟨fun h ↦ ⟨hω, h⟩, fun h ↦ h.2⟩
  rw [measure_congr hae]
  exact hbound.1.trans hbound.2

end Theorem1

end Papers.arxiv_2604_16062
