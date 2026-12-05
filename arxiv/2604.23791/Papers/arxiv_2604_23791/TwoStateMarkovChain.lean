module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chatchawan Panraksa, "Finite-sample
   Borel--Cantelli inequalities under mixing conditions", arXiv:2604.23791,
   https://arxiv.org/abs/2604.23791, DOI: https://doi.org/10.1016/j.spl.2026.110902. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.MixingMoments
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.Stationary

/-!
# Stationary Two-State Markov Chain Mixing, Union Probabilities, and Local Overlaps

This module formalizes the stationary irreducible aperiodic two-state Markov chain on `Bool`
(`false` representing state $0$ and `true` representing state $1$) with transition matrix
$P = \begin{psmallmatrix} 1 - a & a \\ b & 1 - b \end{psmallmatrix}$ for $a, b \in (0, 1)$,
computing its exact $n$-step transition probabilities, normalized total-variation distance to
stationarity, full-chain $\varphi$-mixing and $\alpha$-mixing coefficients, exact finite-horizon
union probability, and supplemental stationary lag-$d$ pairwise overlap from Section 4 (`sec:ex`)
of Chatchawan Panraksa, *Finite-sample Borel--Cantelli inequalities under mixing conditions*
(`arXiv:2604.23791v3`, `manuscript.tex`).

## Main declarations

- `Papers.«arxiv-2604.23791».twoStateKernel`, `Papers.«arxiv-2604.23791».twoStateStationary`,
  `Papers.«arxiv-2604.23791».twoStateLaw`, `Papers.«arxiv-2604.23791».twoStateEvent`,
  `Papers.«arxiv-2604.23791».isMarkovKernel_twoStateKernel`,
  `Papers.«arxiv-2604.23791».isProbabilityMeasure_twoStateStationary`,
  `Papers.«arxiv-2604.23791».isProbabilityMeasure_twoStateLaw`,
  `Papers.«arxiv-2604.23791».invariant_twoStateStationary`,
  `Papers.«arxiv-2604.23791».measurePreserving_shift_twoStateLaw`,
  `Papers.«arxiv-2604.23791».isIrreducible_twoStateKernel`,
  `Papers.«arxiv-2604.23791».isAperiodic_twoStateKernel`,
  `Papers.«arxiv-2604.23791».twoStateLaw_real_twoStateEvent`,
  `Papers.«arxiv-2604.23791».twoStateLaw_real_twoStateEvent_compl`.
- `Papers.«arxiv-2604.23791».twoStateKernel_pow_false_real_singleton_true`,
  `Papers.«arxiv-2604.23791».twoStateKernel_pow_false_real_singleton_false`,
  `Papers.«arxiv-2604.23791».twoStateKernel_pow_true_real_singleton_true`,
  `Papers.«arxiv-2604.23791».twoStateKernel_pow_true_real_singleton_false`,
  `Papers.«arxiv-2604.23791».twoStateTvDist`,
  `Papers.«arxiv-2604.23791».sSup_twoStateTvDist_twoStateKernel_pow`,
  `Papers.«arxiv-2604.23791».max_twoStateStationary_mul_abs_pow_le`,
  `Papers.«arxiv-2604.23791».sSup_twoStateTvDist_twoStateKernel_pow_le`.
- `Papers.«arxiv-2604.23791».natProcessPhiMixing_twoStateLaw`,
  `Papers.«arxiv-2604.23791».natProcessPhiMixing_twoStateLaw_le`,
  `Papers.«arxiv-2604.23791».natProcessAlphaMixing_twoStateLaw`,
  `Papers.«arxiv-2604.23791».natProcessAlphaMixing_twoStateLaw_le`,
  `Papers.«arxiv-2604.23791».natProcessPhiMixing_twoStateLaw_eq_zero_of_add_eq_one`,
  `Papers.«arxiv-2604.23791».indep_natPastSigma_natFutureSigma_twoStateLaw_of_add_eq_one`,
  `Papers.«arxiv-2604.23791».natProcessPhiMixing_twoStateLaw_pos_of_add_ne_one`.
- `Papers.«arxiv-2604.23791».twoStateLaw_real_biInter_Icc_compl`,
  `Papers.«arxiv-2604.23791».twoStateLaw_real_biUnion_Icc`,
  `Papers.«arxiv-2604.23791».twoStateLaw_real_twoStateEvent_inter_add`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2604.23791v3`, Section 4, `sec:ex`):

- Two-state Markov chain example (Section 4, `sec:ex`):
  `twoStateKernel`, `twoStateStationary`, `twoStateLaw`, `twoStateLaw_eq_markovChainLaw`,
  `twoStateEvent`, `isMarkovKernel_twoStateKernel`, `isProbabilityMeasure_twoStateStationary`,
  `isProbabilityMeasure_twoStateLaw`, `invariant_twoStateStationary`,
  `measurePreserving_shift_twoStateLaw`, `isIrreducible_twoStateKernel`,
  `isAperiodic_twoStateKernel`, `twoStateLaw_real_twoStateEvent`,
  `twoStateLaw_real_twoStateEvent_compl`, `sum_Icc_twoStateLaw_real_twoStateEvent`,
  `twoStateKernel_pow_false_real_singleton_true`, `twoStateKernel_pow_false_real_singleton_false`,
  `twoStateKernel_pow_true_real_singleton_true`, `twoStateKernel_pow_true_real_singleton_false`,
  `twoStateTvDist`, `twoStateTvDist_eq_abs_sub_singleton_true`,
  `twoStateTvDist_twoStateKernel_pow_false`, `twoStateTvDist_twoStateKernel_pow_true`,
  `sSup_twoStateTvDist_twoStateKernel_pow`, `max_twoStateStationary_mul_abs_pow_le`,
  `sSup_twoStateTvDist_twoStateKernel_pow_le`,
  `natProcessPhiMixing_twoStateLaw_eq_sSup_twoStateTvDist`, `natProcessPhiMixing_twoStateLaw`,
  `natProcessPhiMixing_twoStateLaw_le`, `natProcessAlphaMixing_twoStateLaw`,
  `natProcessAlphaMixing_twoStateLaw_le`, `natProcessPhiMixing_twoStateLaw_eq_zero_of_add_eq_one`,
  `natProcessAlphaMixing_twoStateLaw_eq_zero_of_add_eq_one`,
  `indep_natPastSigma_natFutureSigma_twoStateLaw_of_add_eq_one`,
  `natProcessPhiMixing_twoStateLaw_pos_of_add_ne_one`,
  `natProcessAlphaMixing_twoStateLaw_pos_of_add_ne_one`,
  `twoStateLaw_real_biInter_Icc_compl`, `twoStateLaw_real_biUnion_Icc`.
- Supplemental stationary lag-$d$ pairwise overlap:
  `twoStateLaw_real_twoStateEvent_inter_add`.
-/

@[expose] public section

namespace Papers.arxiv_2604_23791

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### 1. Transition kernel, stationary law, trajectory law, and coordinate events -/

section Definitions

/-- Transition kernel on `Bool` (`false` as state $0$ and `true` as state $1$) with transition
probabilities $P(0, 0) = 1 - a$, $P(0, 1) = a$, $P(1, 0) = b$, and $P(1, 1) = 1 - b$. -/
noncomputable def twoStateKernel (a b : ℝ) : Kernel Bool Bool where
  toFun x := match x with
    | false => ENNReal.ofReal (1 - a) • Measure.dirac false + ENNReal.ofReal a • Measure.dirac true
    | true => ENNReal.ofReal b • Measure.dirac false + ENNReal.ofReal (1 - b) • Measure.dirac true
  measurable' := measurable_of_finite _

/-- Definitional expansion of `twoStateKernel`. -/
theorem twoStateKernel_def (a b : ℝ) : twoStateKernel a b =
    { toFun := fun x ↦ match x with
        | false => ENNReal.ofReal (1 - a) • Measure.dirac false + ENNReal.ofReal a • .dirac true
        | true => ENNReal.ofReal b • Measure.dirac false + ENNReal.ofReal (1 - b) • .dirac true
      measurable' := measurable_of_finite _ } := rfl

@[simp, grind =] theorem twoStateKernel_false (a b : ℝ) : twoStateKernel a b false =
    ENNReal.ofReal (1 - a) • Measure.dirac false + ENNReal.ofReal a • Measure.dirac true := rfl

@[simp, grind =] theorem twoStateKernel_true (a b : ℝ) : twoStateKernel a b true =
    ENNReal.ofReal b • Measure.dirac false + ENNReal.ofReal (1 - b) • Measure.dirac true := rfl

@[grind =] theorem twoStateKernel_false_singleton_false (a b : ℝ) :
    twoStateKernel a b false {false} = ENNReal.ofReal (1 - a) := by simp
@[grind =] theorem twoStateKernel_false_singleton_true (a b : ℝ) :
    twoStateKernel a b false {true} = ENNReal.ofReal a := by simp
@[grind =] theorem twoStateKernel_true_singleton_false (a b : ℝ) :
    twoStateKernel a b true {false} = ENNReal.ofReal b := by simp
@[grind =] theorem twoStateKernel_true_singleton_true (a b : ℝ) :
    twoStateKernel a b true {true} = ENNReal.ofReal (1 - b) := by simp

/-- Stationary law $\pi = \frac{b}{a+b}\delta_{\mathrm{false}} +
\frac{a}{a+b}\delta_{\mathrm{true}}$ on `Bool`. -/
noncomputable def twoStateStationary (a b : ℝ) : Measure Bool :=
  ENNReal.ofReal (b / (a + b)) • Measure.dirac false +
    ENNReal.ofReal (a / (a + b)) • Measure.dirac true

/-- Definitional expansion of `twoStateStationary`. -/
theorem twoStateStationary_def (a b : ℝ) :
    twoStateStationary a b = ENNReal.ofReal (b / (a + b)) • Measure.dirac false +
      ENNReal.ofReal (a / (a + b)) • Measure.dirac true := rfl

@[simp, grind =] theorem twoStateStationary_singleton_false (a b : ℝ) :
    twoStateStationary a b {false} = ENNReal.ofReal (b / (a + b)) := by
  simp [twoStateStationary_def]
@[simp, grind =] theorem twoStateStationary_singleton_true (a b : ℝ) :
    twoStateStationary a b {true} = ENNReal.ofReal (a / (a + b)) := by
  simp [twoStateStationary_def]

/-- Trajectory law on `ℕ → Bool` of the stationary two-state Markov chain, equal to
`markovChainLaw (twoStateStationary a b) (twoStateKernel a b)` when `twoStateKernel a b` is a
Markov kernel and `0` otherwise. -/
noncomputable def twoStateLaw (a b : ℝ) : Measure (ℕ → Bool) :=
  @dite _ (IsMarkovKernel (twoStateKernel a b)) (Classical.propDecidable _)
    (fun h ↦ @markovChainLaw Bool _ (twoStateStationary a b) (twoStateKernel a b) h) (fun _ ↦ 0)

/-- Definitional expansion of `twoStateLaw`. -/
theorem twoStateLaw_def (a b : ℝ) :
    twoStateLaw a b = @dite _ (IsMarkovKernel (twoStateKernel a b)) (Classical.propDecidable _)
      (fun h ↦ @markovChainLaw Bool _ (twoStateStationary a b) (twoStateKernel a b) h)
      (fun _ ↦ 0) := rfl

/-- When `twoStateKernel a b` is a Markov kernel, `twoStateLaw a b` equals
`markovChainLaw (twoStateStationary a b) (twoStateKernel a b)`. -/
theorem twoStateLaw_eq_markovChainLaw_of_isMarkovKernel (a b : ℝ)
    [h : IsMarkovKernel (twoStateKernel a b)] :
    twoStateLaw a b = markovChainLaw (twoStateStationary a b) (twoStateKernel a b) := by
  rw [twoStateLaw_def, dite_eq_left_of_eq_true (eq_true h)]

/-- Coordinate event $\{X_k = 1\} = \{\omega : \mathbb{N} \to \mathrm{Bool} \mid
\omega(k) = \mathrm{true}\}$. -/
def twoStateEvent (k : ℕ) : Set (ℕ → Bool) := {ω | ω k = true}

/-- Definitional expansion of `twoStateEvent`. -/
theorem twoStateEvent_def (k : ℕ) : twoStateEvent k = {ω | ω k = true} := rfl

@[simp, grind =] theorem mem_twoStateEvent {k : ℕ} {ω : ℕ → Bool} :
    ω ∈ twoStateEvent k ↔ ω k = true := Iff.rfl

/-- Preimage representation of `twoStateEvent k` along the time-`k` projection. -/
theorem twoStateEvent_eq_preimage (k : ℕ) :
    twoStateEvent k = (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true} := rfl

/-- Preimage representation of `(twoStateEvent k)ᶜ` along the time-`k` projection. -/
theorem twoStateEvent_compl_eq_preimage (k : ℕ) :
    (twoStateEvent k)ᶜ = (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {false} := by
  ext ω; cases h : ω k <;> simp [h]

/-- Measurability of `twoStateEvent k` in the product $\sigma$-algebra on `ℕ → Bool`. -/
@[simp, measurability] theorem measurableSet_twoStateEvent (k : ℕ) :
    MeasurableSet (twoStateEvent k) :=
  (measurableSet_singleton true).preimage (measurable_pi_apply k)

/-- For `k ≤ t`, `twoStateEvent k` is measurable with respect to `natPastSigma` up to time `t`. -/
theorem measurableSet_natPastSigma_twoStateEvent {k t : ℕ} (hkt : k ≤ t) :
    MeasurableSet[natPastSigma (fun n (ω : ℕ → Bool) ↦ ω n) t] (twoStateEvent k) :=
  (measurableSet_singleton true).preimage (measurable_natPastSigma_of_le _ hkt)

/-- For `t ≤ k`, `twoStateEvent k` is measurable with respect to `natFutureSigma` from time `t`. -/
theorem measurableSet_natFutureSigma_twoStateEvent {t k : ℕ} (htk : t ≤ k) :
    MeasurableSet[natFutureSigma (fun n (ω : ℕ → Bool) ↦ ω n) t] (twoStateEvent k) :=
  (measurableSet_singleton true).preimage (measurable_natFutureSigma_of_le _ htk)

end Definitions

/-! ### 2. Markov property, stationarity, irreducibility, aperiodicity, and marginals -/

section BasicProperties

private lemma set_bool_cases (S : Set Bool) :
    S = ∅ ∨ S = Set.univ ∨ S = {true} ∨ S = {false} := by
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · right; left; ext x; cases x <;> simp [ht, hf]
  · right; right; left; ext x; cases x <;> simp [ht, hf]
  · right; right; right; ext x; cases x <;> simp [ht, hf]
  · left; ext x; cases x <;> simp [ht, hf]

private lemma bool_probReal_false (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ.real {false} = 1 - μ.real {true} := by
  have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext x; cases x <;> simp
  rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_singleton true)]

private lemma isProbabilityMeasure_add_dirac_bool {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal p • Measure.dirac false + ENNReal.ofReal q • Measure.dirac true) :=
  ⟨by simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one, ← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]⟩

private lemma lintegral_add_dirac_bool (c₀ c₁ : ℝ≥0∞) (f : Bool → ℝ≥0∞) :
    ∫⁻ x, f x ∂(c₀ • Measure.dirac false + c₁ • Measure.dirac true) =
      c₀ * f false + c₁ * f true := by
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_finite f), lintegral_dirac' _ (measurable_of_finite f),
    smul_eq_mul, smul_eq_mul]

variable {a b : ℝ}

/-- For $a, b \in (0, 1)$, `twoStateKernel a b` is a Markov kernel. -/
theorem isMarkovKernel_twoStateKernel (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    IsMarkovKernel (twoStateKernel a b) := by
  refine ⟨fun x ↦ ?_⟩; cases x
  · exact isProbabilityMeasure_add_dirac_bool (by linarith [ha.2]) ha.1.le (by ring)
  · exact isProbabilityMeasure_add_dirac_bool hb.1.le (by linarith [hb.2]) (by ring)

/-- For $a, b \in (0, 1)$, `twoStateLaw a b` equals
`markovChainLaw (twoStateStationary a b) (twoStateKernel a b)`. -/
theorem twoStateLaw_eq_markovChainLaw (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    have := isMarkovKernel_twoStateKernel ha hb
    twoStateLaw a b = markovChainLaw (twoStateStationary a b) (twoStateKernel a b) := by
  have := isMarkovKernel_twoStateKernel ha hb
  exact twoStateLaw_eq_markovChainLaw_of_isMarkovKernel a b

/-- For $a, b \in (0, 1)$, `twoStateStationary a b` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_twoStateStationary (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) : IsProbabilityMeasure (twoStateStationary a b) := by
  have hab : 0 < a + b := add_pos ha.1 hb.1
  exact isProbabilityMeasure_add_dirac_bool (div_nonneg hb.1.le hab.le)
    (div_nonneg ha.1.le hab.le) (by field_simp [hab.ne']; ring)

/-- For $a, b \in (0, 1)$, `twoStateLaw a b` is a probability measure on `ℕ → Bool`. -/
theorem isProbabilityMeasure_twoStateLaw (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (twoStateLaw a b) := by
  have hκ := isMarkovKernel_twoStateKernel ha hb
  have hπ := isProbabilityMeasure_twoStateStationary ha hb
  rw [twoStateLaw_eq_markovChainLaw_of_isMarkovKernel]; infer_instance

/-- Real stationary mass of `{true}` under `twoStateStationary a b` for $a, b \in (0, 1)$. -/
theorem twoStateStationary_real_singleton_true (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) : (twoStateStationary a b).real {true} = a / (a + b) := by
  rw [measureReal_def, twoStateStationary_singleton_true,
    ENNReal.toReal_ofReal (div_nonneg ha.1.le (add_pos ha.1 hb.1).le)]

/-- Real stationary mass of `{false}` under `twoStateStationary a b` for $a, b \in (0, 1)$. -/
theorem twoStateStationary_real_singleton_false (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) : (twoStateStationary a b).real {false} = b / (a + b) := by
  rw [measureReal_def, twoStateStationary_singleton_false,
    ENNReal.toReal_ofReal (div_nonneg hb.1.le (add_pos ha.1 hb.1).le)]

/-- Stationarity of `twoStateStationary a b` under `twoStateKernel a b` for $a, b \in (0, 1)$. -/
theorem invariant_twoStateStationary (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    (twoStateKernel a b).Invariant (twoStateStationary a b) := by
  have hab : 0 < a + b := add_pos ha.1 hb.1
  have hπ0 : 0 ≤ b / (a + b) := div_nonneg hb.1.le hab.le
  have hπ1 : 0 ≤ a / (a + b) := div_nonneg ha.1.le hab.le
  refine Measure.ext_of_singleton fun y ↦ ?_
  conv_lhs => rw [Measure.bind_apply (measurableSet_singleton y) (twoStateKernel a b).aemeasurable,
    twoStateStationary_def, lintegral_add_dirac_bool]
  cases y
  · rw [twoStateKernel_false_singleton_false, twoStateKernel_true_singleton_false,
      twoStateStationary_singleton_false, ← ENNReal.ofReal_mul hπ0, ← ENNReal.ofReal_mul hπ1,
      ← ENNReal.ofReal_add (mul_nonneg hπ0 (by linarith [ha.2])) (mul_nonneg hπ1 hb.1.le)]
    congr 1; field_simp [hab.ne']; ring
  · rw [twoStateKernel_false_singleton_true, twoStateKernel_true_singleton_true,
      twoStateStationary_singleton_true, ← ENNReal.ofReal_mul hπ0, ← ENNReal.ofReal_mul hπ1,
      ← ENNReal.ofReal_add (mul_nonneg hπ0 ha.1.le) (mul_nonneg hπ1 (by linarith [hb.2]))]
    congr 1; field_simp [hab.ne']; ring

/-- Shift invariance of the stationary trajectory law `twoStateLaw a b` for $a, b \in (0, 1)$. -/
theorem measurePreserving_shift_twoStateLaw (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurePreserving (shift Bool) (twoStateLaw a b) (twoStateLaw a b) := by
  have hκ := isMarkovKernel_twoStateKernel ha hb
  have hπ := isProbabilityMeasure_twoStateStationary ha hb
  rw [twoStateLaw_eq_markovChainLaw_of_isMarkovKernel]
  exact (invariant_twoStateStationary ha hb).measurePreserving_shift_markovChainLaw

/-- Irreducibility of `twoStateKernel a b` with respect to `twoStateStationary a b`. -/
theorem isIrreducible_twoStateKernel (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    Kernel.IsIrreducible (twoStateStationary a b) (twoStateKernel a b) := by
  rw [Kernel.isIrreducible_iff]; intro A _ hπA x
  have hne : A.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hπA
    exact lt_irrefl 0 hπA
  obtain ⟨y, hy⟩ := hne; refine ⟨1, ?_⟩; rw [pow_one]
  refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hy))
  cases x <;> cases y <;> simp [ENNReal.ofReal_pos, ha.1, ha.2, hb.1, hb.2]

/-- Aperiodicity of `twoStateKernel a b` for $a, b \in (0, 1)$. -/
theorem isAperiodic_twoStateKernel (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    (twoStateKernel a b).IsAperiodic := by
  rw [Kernel.isAperiodic_iff]; intro x; refine Kernel.period_eq_one_of_pos_apply ?_
  cases x <;> simp [ENNReal.ofReal_pos, ha.2, hb.2]

private lemma twoStateLaw_map_eval_eq (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (k : ℕ) : (twoStateLaw a b).map (fun ω : ℕ → Bool ↦ ω k) = twoStateStationary a b := by
  have hκ := isMarkovKernel_twoStateKernel ha hb
  rw [twoStateLaw_eq_markovChainLaw_of_isMarkovKernel, Measure.markovChainLaw_map_eval,
    (invariant_twoStateStationary ha hb).pow_comp k]

private lemma twoStateLaw_real_preimage_eval (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) (D : Set Bool) :
    (twoStateLaw a b).real ((fun ω : ℕ → Bool ↦ ω k) ⁻¹' D) = (twoStateStationary a b).real D := by
  rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply k) (.of_discrete),
    twoStateLaw_map_eval_eq ha hb k, ← measureReal_def]

/-- Exact stationary marginal probability $\mathbb{P}(X_k = 1) = \frac{a}{a + b}$ for
$a, b \in (0, 1)$. -/
theorem twoStateLaw_real_twoStateEvent (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (k : ℕ) : (twoStateLaw a b).real (twoStateEvent k) = a / (a + b) := by
  rw [twoStateEvent_eq_preimage, twoStateLaw_real_preimage_eval ha hb k {true},
    twoStateStationary_real_singleton_true ha hb]

/-- Exact stationary complementary marginal probability $\mathbb{P}(X_k = 0) = \frac{b}{a + b}$
for $a, b \in (0, 1)$. -/
theorem twoStateLaw_real_twoStateEvent_compl (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (twoStateLaw a b).real (twoStateEvent k)ᶜ = b / (a + b) := by
  rw [twoStateEvent_compl_eq_preimage, twoStateLaw_real_preimage_eval ha hb k {false},
    twoStateStationary_real_singleton_false ha hb]

/-- Cumulative marginal sum $S_N = \sum_{k=1}^N \mathbb{P}(A_k) = N \cdot \frac{a}{a + b}$ for the
stationary two-state Markov chain. -/
theorem sum_Icc_twoStateLaw_real_twoStateEvent (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (twoStateLaw a b).real (twoStateEvent k) = (N : ℝ) * (a / (a + b)) := by
  simp [twoStateLaw_real_twoStateEvent ha hb]

end BasicProperties

/-! ### 3. Exact $n$-step transition probabilities and total-variation distance -/

section TransitionPowersAndTV

variable {a b : ℝ}

private lemma twoStateKernel_pow_real_singleton_true_pair (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (((twoStateKernel a b ^ n) false).real {true} =
        a / (a + b) - (a / (a + b)) * (1 - a - b) ^ n) ∧
      (((twoStateKernel a b ^ n) true).real {true} =
        a / (a + b) + (b / (a + b)) * (1 - a - b) ^ n) := by
  set κ := twoStateKernel a b
  have hκ := isMarkovKernel_twoStateKernel ha hb
  have hab : 0 < a + b := add_pos ha.1 hb.1
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def]
    refine ⟨by simp [Kernel.id_apply, Measure.real], ?_⟩
    simp only [Kernel.id_apply, Measure.real, Measure.dirac_apply' true
      (measurableSet_singleton true), Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
      ENNReal.toReal_one, pow_zero, mul_one]; field_simp [hab.ne']
  | succ n ih =>
    have hstep (x : Bool) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
        (hx : κ x = ENNReal.ofReal p • Measure.dirac false +
          ENNReal.ofReal q • Measure.dirac true) :
        ((κ ^ (n + 1)) x).real {true} =
          p * ((κ ^ n) false).real {true} + q * ((κ ^ n) true).real {true} := by
      rw [measureReal_def, Kernel.pow_add κ n 1, pow_one,
        Kernel.comp_apply' _ _ _ (measurableSet_singleton true), hx, lintegral_add_dirac_bool,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
        ← measureReal_def, ← measureReal_def]
    refine ⟨?_, ?_⟩
    · rw [hstep false (by linarith [ha.2]) ha.1.le rfl, ih.1, ih.2, pow_succ]
      field_simp [hab.ne']; ring
    · rw [hstep true hb.1.le (by linarith [hb.2]) rfl, ih.1, ih.2, pow_succ]
      field_simp [hab.ne']; ring

/-- Exact $n$-step probability $P^n(0, 1) = \frac{a}{a+b} - \frac{a}{a+b}(1 - a - b)^n$. -/
theorem twoStateKernel_pow_false_real_singleton_true (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ((twoStateKernel a b ^ n) false).real {true} =
      a / (a + b) - (a / (a + b)) * (1 - a - b) ^ n :=
  (twoStateKernel_pow_real_singleton_true_pair ha hb n).1

/-- Exact $n$-step probability $P^n(0, 0) = \frac{b}{a+b} + \frac{a}{a+b}(1 - a - b)^n$. -/
theorem twoStateKernel_pow_false_real_singleton_false (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ((twoStateKernel a b ^ n) false).real {false} =
      b / (a + b) + (a / (a + b)) * (1 - a - b) ^ n := by
  have hκ := isMarkovKernel_twoStateKernel ha hb
  have hab : 0 < a + b := add_pos ha.1 hb.1
  rw [bool_probReal_false ((twoStateKernel a b ^ n) false),
    twoStateKernel_pow_false_real_singleton_true ha hb n]; field_simp [hab.ne']; ring

/-- Exact $n$-step probability $P^n(1, 1) = \frac{a}{a+b} + \frac{b}{a+b}(1 - a - b)^n$. -/
theorem twoStateKernel_pow_true_real_singleton_true (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ((twoStateKernel a b ^ n) true).real {true} =
      a / (a + b) + (b / (a + b)) * (1 - a - b) ^ n :=
  (twoStateKernel_pow_real_singleton_true_pair ha hb n).2

/-- Exact $n$-step probability $P^n(1, 0) = \frac{b}{a+b} - \frac{b}{a+b}(1 - a - b)^n$. -/
theorem twoStateKernel_pow_true_real_singleton_false (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ((twoStateKernel a b ^ n) true).real {false} =
      b / (a + b) - (b / (a + b)) * (1 - a - b) ^ n := by
  have hκ := isMarkovKernel_twoStateKernel ha hb
  have hab : 0 < a + b := add_pos ha.1 hb.1
  rw [bool_probReal_false ((twoStateKernel a b ^ n) true),
    twoStateKernel_pow_true_real_singleton_true ha hb n]; field_simp [hab.ne']; ring

end TransitionPowersAndTV

section TwoStateTvDist

/-- Normalized total-variation distance $\|\mu - \nu\|_{\mathrm{TV}} = \sup_B |\mu(B) - \nu(B)|$
on `Bool`. -/
noncomputable def twoStateTvDist (μ ν : Measure Bool) : ℝ :=
  sSup {r : ℝ | ∃ B : Set Bool, r = |μ.real B - ν.real B|}

/-- Definitional expansion of `twoStateTvDist`. -/
theorem twoStateTvDist_def (μ ν : Measure Bool) :
    twoStateTvDist μ ν = sSup {r : ℝ | ∃ B : Set Bool, r = |μ.real B - ν.real B|} := rfl

@[simp, grind =] theorem twoStateTvDist_self (μ : Measure Bool) : twoStateTvDist μ μ = 0 := by
  have hset : {r : ℝ | ∃ B : Set Bool, r = |μ.real B - μ.real B|} = {0} := by
    ext r; simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hr⟩ ↦ hr, fun hr ↦ ⟨∅, hr⟩⟩
  rw [twoStateTvDist_def, hset, csSup_singleton]

/-- Symmetry of `twoStateTvDist`. -/
theorem twoStateTvDist_comm (μ ν : Measure Bool) : twoStateTvDist μ ν = twoStateTvDist ν μ := by
  rw [twoStateTvDist_def, twoStateTvDist_def]; congr 1; ext r
  exact ⟨fun ⟨B, hr⟩ ↦ ⟨B, hr.trans (abs_sub_comm _ _)⟩,
    fun ⟨B, hr⟩ ↦ ⟨B, hr.trans (abs_sub_comm _ _)⟩⟩

/-- Nonnegativity of `twoStateTvDist`. -/
theorem twoStateTvDist_nonneg (μ ν : Measure Bool) : 0 ≤ twoStateTvDist μ ν :=
  Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Eventwise discrepancy bound `|μ.real B - ν.real B| ≤ twoStateTvDist μ ν` on `Bool`. -/
theorem abs_measureReal_sub_le_twoStateTvDist (μ ν : Measure Bool) (B : Set Bool) :
    |μ.real B - ν.real B| ≤ twoStateTvDist μ ν := by
  have hrange : {r : ℝ | ∃ C : Set Bool, r = |μ.real C - ν.real C|} =
      Set.range fun C : Set Bool ↦ |μ.real C - ν.real C| := by ext r; simp [eq_comm]
  rw [twoStateTvDist_def, hrange]; exact le_csSup (Set.finite_range _).bddAbove ⟨B, rfl⟩

/-- For probability measures on `Bool`, `twoStateTvDist μ ν = |μ.real {true} - ν.real {true}|`. -/
theorem twoStateTvDist_eq_abs_sub_singleton_true (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    twoStateTvDist μ ν = |μ.real {true} - ν.real {true}| := by
  refine le_antisymm ?_ (abs_measureReal_sub_le_twoStateTvDist μ ν {true})
  rw [twoStateTvDist_def]; refine csSup_le ⟨0, ∅, by simp⟩ fun r ⟨B, hr⟩ ↦ ?_; subst hr
  rcases set_bool_cases B with rfl | rfl | rfl | rfl
  · simp
  · rw [probReal_univ, probReal_univ, sub_self, abs_zero]; exact abs_nonneg _
  · exact le_rfl
  · rw [bool_probReal_false μ, bool_probReal_false ν,
      show (1 - μ.real {true}) - (1 - ν.real {true}) = -(μ.real {true} - ν.real {true}) by ring,
      abs_neg]

private lemma sSup_range_bool (f : Bool → ℝ) : sSup (Set.range f) = max (f false) (f true) := by
  have hle : ∀ y ∈ Set.range f, y ≤ max (f false) (f true) :=
    fun _ ⟨x, hx⟩ ↦ hx ▸ Bool.casesOn x (le_max_left _ _) (le_max_right _ _)
  exact le_antisymm (csSup_le (Set.range_nonempty f) hle)
    (max_le (le_csSup ⟨_, hle⟩ ⟨false, rfl⟩) (le_csSup ⟨_, hle⟩ ⟨true, rfl⟩))

variable {a b : ℝ}

/-- Exact total-variation distance $\|P^n(0, \cdot) - \pi\|_{\mathrm{TV}} =
\frac{a}{a+b}|1 - a - b|^n$ from `false`. -/
theorem twoStateTvDist_twoStateKernel_pow_false (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    twoStateTvDist ((twoStateKernel a b ^ n) false) (twoStateStationary a b) =
      (a / (a + b)) * |1 - a - b| ^ n := by
  have hκ := isMarkovKernel_twoStateKernel ha hb
  have hπ := isProbabilityMeasure_twoStateStationary ha hb
  rw [twoStateTvDist_eq_abs_sub_singleton_true,
    twoStateKernel_pow_false_real_singleton_true ha hb n,
    twoStateStationary_real_singleton_true ha hb,
    show a / (a + b) - (a / (a + b)) * (1 - a - b) ^ n - a / (a + b) =
      -((a / (a + b)) * (1 - a - b) ^ n) by ring,
    abs_neg, abs_mul, abs_of_nonneg (div_nonneg ha.1.le (add_pos ha.1 hb.1).le), abs_pow]

/-- Exact total-variation distance $\|P^n(1, \cdot) - \pi\|_{\mathrm{TV}} =
\frac{b}{a+b}|1 - a - b|^n$ from `true`. -/
theorem twoStateTvDist_twoStateKernel_pow_true (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    twoStateTvDist ((twoStateKernel a b ^ n) true) (twoStateStationary a b) =
      (b / (a + b)) * |1 - a - b| ^ n := by
  have hκ := isMarkovKernel_twoStateKernel ha hb
  have hπ := isProbabilityMeasure_twoStateStationary ha hb
  rw [twoStateTvDist_eq_abs_sub_singleton_true,
    twoStateKernel_pow_true_real_singleton_true ha hb n,
    twoStateStationary_real_singleton_true ha hb,
    show a / (a + b) + (b / (a + b)) * (1 - a - b) ^ n - a / (a + b) =
      (b / (a + b)) * (1 - a - b) ^ n by ring,
    abs_mul, abs_of_nonneg (div_nonneg hb.1.le (add_pos ha.1 hb.1).le), abs_pow]

/-- Worst-case $n$-step total-variation identity $\sup_x \|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} =
\max\{\frac{b}{a+b}, \frac{a}{a+b}\} |1 - a - b|^n$. -/
theorem sSup_twoStateTvDist_twoStateKernel_pow (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    sSup (Set.range fun x : Bool ↦
        twoStateTvDist ((twoStateKernel a b ^ n) x) (twoStateStationary a b)) =
      max (b / (a + b)) (a / (a + b)) * |1 - a - b| ^ n := by
  rw [sSup_range_bool, twoStateTvDist_twoStateKernel_pow_false ha hb n,
    twoStateTvDist_twoStateKernel_pow_true ha hb n, max_comm,
    ← max_mul_of_nonneg _ _ (pow_nonneg (abs_nonneg _) n)]

/-- For $a, b \in (0, 1)$, $\max\{\frac{b}{a+b}, \frac{a}{a+b}\} |1 - a - b|^n \le
|1 - a - b|^n$. -/
theorem max_twoStateStationary_mul_abs_pow_le (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    max (b / (a + b)) (a / (a + b)) * |1 - a - b| ^ n ≤ |1 - a - b| ^ n := by
  have hab : 0 < a + b := add_pos ha.1 hb.1
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) n)
    (max_le ((div_le_one hab).mpr (by linarith [ha.1])) ((div_le_one hab).mpr (by linarith [hb.1])))

/-- Worst-case $n$-step total-variation upper bound
$\sup_x \|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le |1 - a - b|^n$ for $a, b \in (0, 1)$. -/
theorem sSup_twoStateTvDist_twoStateKernel_pow_le (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    sSup (Set.range fun x : Bool ↦
        twoStateTvDist ((twoStateKernel a b ^ n) x) (twoStateStationary a b)) ≤
      |1 - a - b| ^ n :=
  (sSup_twoStateTvDist_twoStateKernel_pow ha hb n).trans_le
    (max_twoStateStationary_mul_abs_pow_le ha hb n)

end TwoStateTvDist

/-! ### 4. Exact full-chain $\varphi$-mixing and $\alpha$-mixing coefficients -/

section MixingCoefficients

variable {a b : ℝ}

private lemma twoStateLaw_real_preimage_zero_inter_eval (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (x : Bool) (B₀ : Set Bool) :
    (twoStateLaw a b).real
        ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {x} ∩ (fun ω : ℕ → Bool ↦ ω n) ⁻¹' B₀) =
      (twoStateStationary a b).real {x} * ((twoStateKernel a b ^ n) x).real B₀ := by
  set κ := twoStateKernel a b
  have hκ := isMarkovKernel_twoStateKernel ha hb
  set E : Set (ℕ → Bool) := (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {x} ∩ (fun ω : ℕ → Bool ↦ ω n) ⁻¹' B₀
  have hE : MeasurableSet E := ((measurableSet_singleton x).preimage (measurable_pi_apply 0)).inter
    (MeasurableSet.of_discrete.preimage (measurable_pi_apply n))
  have hdirac (z : Bool) : κ.markovChainKernel z E = if z = x then (κ ^ n) x B₀ else 0 := by
    rw [Kernel.markovChainKernel_apply]
    by_cases hzx : z = x
    · subst hzx; simp only [↓reduceIte]
      have hae : (E : Set (ℕ → Bool)) =ᵐ[markovChainLaw (Measure.dirac z) κ]
          (fun ω : ℕ → Bool ↦ ω n) ⁻¹' B₀ :=
        (markovChainLaw_dirac_ae_apply_zero κ z).mono fun ω hω ↦
          ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
      rw [measure_congr hae, ← Measure.map_apply (measurable_pi_apply n) .of_discrete,
        Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ n).measurable]
    · simp only [hzx, ↓reduceIte]
      have hae : (E : Set (ℕ → Bool)) =ᵐ[markovChainLaw (Measure.dirac z) κ] (∅ : Set _) :=
        (markovChainLaw_dirac_ae_apply_zero κ z).mono fun ω hω ↦
          ⟨fun h ↦ absurd (hω.symm.trans h.1) hzx, False.elim⟩
      rw [measure_congr hae, measure_empty]
  rw [twoStateLaw_eq_markovChainLaw_of_isMarkovKernel, measureReal_def,
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hE κ.markovChainKernel.aemeasurable,
    twoStateStationary_def, lintegral_add_dirac_bool, hdirac false, hdirac true]
  cases x <;> simp [Measure.real, ENNReal.toReal_mul]

/-- Exact full-chain uniform ($\varphi$-) mixing formula for the stationary two-state Markov chain:
$\varphi_X(n) = \max\{\frac{b}{a+b}, \frac{a}{a+b}\} |1 - a - b|^n$ for every $n \in \mathbb{N}$
and $a, b \in (0, 1)$. -/
theorem natProcessPhiMixing_twoStateLaw (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    natProcessPhiMixing (fun k (ω : ℕ → Bool) ↦ ω k) (twoStateLaw a b) n =
      max (b / (a + b)) (a / (a + b)) * |1 - a - b| ^ n := by
  have hκ := isMarkovKernel_twoStateKernel ha hb
  have hπ := isProbabilityMeasure_twoStateStationary ha hb
  have hP := isProbabilityMeasure_twoStateLaw ha hb
  have hπx_pos (x : Bool) : 0 < (twoStateStationary a b).real {x} := by
    cases x
    · rw [twoStateStationary_real_singleton_false ha hb]; exact div_pos hb.1 (add_pos ha.1 hb.1)
    · rw [twoStateStationary_real_singleton_true ha hb]; exact div_pos ha.1 (add_pos ha.1 hb.1)
  set P := twoStateLaw a b
  rw [show natProcessPhiMixing (fun k (ω : ℕ → Bool) ↦ ω k) P n =
      phiMixing (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω 0) inferInstance)
        (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance) P by
    dsimp [P]; rw [twoStateLaw_eq_markovChainLaw_of_isMarkovKernel]
    exact natProcessPhiMixing_markovChainLaw_eq (invariant_twoStateStationary ha hb) n,
    ← sSup_twoStateTvDist_twoStateKernel_pow ha hb n, sSup_range_bool]
  have hmax_nn : 0 ≤ max (twoStateTvDist ((twoStateKernel a b ^ n) false) (twoStateStationary a b))
      (twoStateTvDist ((twoStateKernel a b ^ n) true) (twoStateStationary a b)) :=
    (twoStateTvDist_nonneg _ _).trans (le_max_left _ _)
  have hlow (x : Bool) : twoStateTvDist ((twoStateKernel a b ^ n) x) (twoStateStationary a b) ≤
      phiMixing (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω 0) inferInstance)
        (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance) P := by
    have hpos : 0 < P.real ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {x}) := by
      rw [twoStateLaw_real_preimage_eval ha hb 0 {x}]; exact hπx_pos x
    have hle := le_phiMixing_of_pos
      (mA := MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω 0) inferInstance)
      (mB := MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance) (μ := P)
      ⟨{x}, .of_discrete, rfl⟩ hpos ⟨{true}, .of_discrete, rfl⟩
    rwa [twoStateLaw_real_preimage_zero_inter_eval ha hb n x {true},
      twoStateLaw_real_preimage_eval ha hb 0 {x}, twoStateLaw_real_preimage_eval ha hb n {true},
      mul_div_cancel_left₀ _ (hπx_pos x).ne', ← twoStateTvDist_eq_abs_sub_singleton_true] at hle
  refine le_antisymm (phiMixing_le_iff.mpr fun _ _ ⟨A₀, _, hA⟩ hApos ⟨B₀, _, hB⟩ ↦ ?_)
    (max_le (hlow false) (hlow true))
  subst hA hB
  rcases set_bool_cases A₀ with rfl | rfl | rfl | rfl
  · simp at hApos
  · rw [Set.preimage_univ, Set.univ_inter, probReal_univ, div_one, sub_self, abs_zero]
    exact hmax_nn
  · rw [twoStateLaw_real_preimage_zero_inter_eval ha hb n true B₀,
      twoStateLaw_real_preimage_eval ha hb 0 {true}, twoStateLaw_real_preimage_eval ha hb n B₀,
      mul_div_cancel_left₀ _ (hπx_pos true).ne']
    exact (abs_measureReal_sub_le_twoStateTvDist _ _ B₀).trans (le_max_right _ _)
  · rw [twoStateLaw_real_preimage_zero_inter_eval ha hb n false B₀,
      twoStateLaw_real_preimage_eval ha hb 0 {false}, twoStateLaw_real_preimage_eval ha hb n B₀,
      mul_div_cancel_left₀ _ (hπx_pos false).ne']
    exact (abs_measureReal_sub_le_twoStateTvDist _ _ B₀).trans (le_max_left _ _)

/-- Identification of the lag-$n$ full-chain $\varphi$-mixing coefficient with
$\sup_x \|P^n(x, \cdot) - \pi\|_{\mathrm{TV}}$ for $a, b \in (0, 1)$. -/
theorem natProcessPhiMixing_twoStateLaw_eq_sSup_twoStateTvDist
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    natProcessPhiMixing (fun k (ω : ℕ → Bool) ↦ ω k) (twoStateLaw a b) n =
      sSup (Set.range fun x : Bool ↦
        twoStateTvDist ((twoStateKernel a b ^ n) x) (twoStateStationary a b)) := by
  rw [natProcessPhiMixing_twoStateLaw ha hb n, sSup_twoStateTvDist_twoStateKernel_pow ha hb n]

/-- Geometric upper bound $\varphi_X(n) \le |1 - a - b|^n$ for $a, b \in (0, 1)$. -/
theorem natProcessPhiMixing_twoStateLaw_le (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    natProcessPhiMixing (fun k (ω : ℕ → Bool) ↦ ω k) (twoStateLaw a b) n ≤ |1 - a - b| ^ n :=
  (natProcessPhiMixing_twoStateLaw ha hb n).trans_le (max_twoStateStationary_mul_abs_pow_le ha hb n)

/-- Exact full-chain strong ($\alpha$-) mixing formula
$\alpha_X(n) = \frac{ab}{(a+b)^2} |1 - a - b|^n$ for $a, b \in (0, 1)$. -/
theorem natProcessAlphaMixing_twoStateLaw (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    natProcessAlphaMixing (fun k (ω : ℕ → Bool) ↦ ω k) (twoStateLaw a b) n =
      (a * b / (a + b) ^ 2) * |1 - a - b| ^ n := by
  have hκ := isMarkovKernel_twoStateKernel ha hb
  have hπ := isProbabilityMeasure_twoStateStationary ha hb
  have hP := isProbabilityMeasure_twoStateLaw ha hb
  set P := twoStateLaw a b
  rw [show natProcessAlphaMixing (fun k (ω : ℕ → Bool) ↦ ω k) P n =
      alphaMixing (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω 0) inferInstance)
        (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance) P by
    dsimp [P]; rw [twoStateLaw_eq_markovChainLaw_of_isMarkovKernel]
    exact natProcessAlphaMixing_markovChainLaw_eq (invariant_twoStateStationary ha hb) n]
  set rhs := (a * b / (a + b) ^ 2) * |1 - a - b| ^ n
  have hrhs_nn : 0 ≤ rhs :=
    mul_nonneg (div_nonneg (mul_nonneg ha.1.le hb.1.le) (sq_nonneg _))
      (pow_nonneg (abs_nonneg _) n)
  have hprod (x : Bool) : (twoStateStationary a b).real {x} *
      twoStateTvDist ((twoStateKernel a b ^ n) x) (twoStateStationary a b) = rhs := by
    cases x
    · rw [twoStateStationary_real_singleton_false ha hb,
        twoStateTvDist_twoStateKernel_pow_false ha hb n, ← mul_assoc, div_mul_div_comm,
        mul_comm b a, ← sq]
    · rw [twoStateStationary_real_singleton_true ha hb,
        twoStateTvDist_twoStateKernel_pow_true ha hb n, ← mul_assoc, div_mul_div_comm, ← sq]
  have hsingleton (x : Bool) (B₀ : Set Bool) :
      |P.real ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {x} ∩ (fun ω : ℕ → Bool ↦ ω n) ⁻¹' B₀) -
          P.real ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {x}) *
            P.real ((fun ω : ℕ → Bool ↦ ω n) ⁻¹' B₀)| ≤ rhs := by
    rw [twoStateLaw_real_preimage_zero_inter_eval ha hb n x B₀,
      twoStateLaw_real_preimage_eval ha hb 0 {x}, twoStateLaw_real_preimage_eval ha hb n B₀,
      ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact (mul_le_mul_of_nonneg_left (abs_measureReal_sub_le_twoStateTvDist _ _ B₀)
      measureReal_nonneg).trans_eq (hprod x)
  refine le_antisymm (alphaMixing_le_iff.mpr fun _ _ ⟨A₀, _, hA⟩ ⟨B₀, _, hB⟩ ↦ ?_) ?_
  · subst hA hB
    rcases set_bool_cases A₀ with rfl | rfl | rfl | rfl
    · simpa using hrhs_nn
    · rw [Set.preimage_univ, Set.univ_inter, probReal_univ, one_mul, sub_self, abs_zero]
      exact hrhs_nn
    · exact hsingleton true B₀
    · exact hsingleton false B₀
  · have hle := le_alphaMixing
      (mA := MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω 0) inferInstance)
      (mB := MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance) (μ := P)
      ⟨{true}, .of_discrete, rfl⟩ ⟨{true}, .of_discrete, rfl⟩
    rwa [twoStateLaw_real_preimage_zero_inter_eval ha hb n true {true},
      twoStateLaw_real_preimage_eval ha hb 0 {true},
      twoStateLaw_real_preimage_eval ha hb n {true}, ← mul_sub, abs_mul,
      abs_of_nonneg measureReal_nonneg, ← twoStateTvDist_eq_abs_sub_singleton_true,
      hprod true] at hle

/-- Geometric upper bound $\alpha_X(n) \le \frac{1}{4}|1 - a - b|^n$ for $a, b \in (0, 1)$. -/
theorem natProcessAlphaMixing_twoStateLaw_le (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    natProcessAlphaMixing (fun k (ω : ℕ → Bool) ↦ ω k) (twoStateLaw a b) n ≤
      (1 / 4 : ℝ) * |1 - a - b| ^ n := by
  have hab : 0 < (a + b) ^ 2 := sq_pos_of_pos (add_pos ha.1 hb.1)
  have hq : a * b / (a + b) ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ hab]; nlinarith [sq_nonneg (a - b)]
  rw [natProcessAlphaMixing_twoStateLaw ha hb n]
  exact mul_le_mul_of_nonneg_right hq (pow_nonneg (abs_nonneg _) n)

/-- When $a + b = 1$, $\varphi_X(n) = 0$ at every positive lag $n \ge 1$. -/
theorem natProcessPhiMixing_twoStateLaw_eq_zero_of_add_eq_one (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a + b = 1) {n : ℕ} (hn : 1 ≤ n) :
    natProcessPhiMixing (fun k (ω : ℕ → Bool) ↦ ω k) (twoStateLaw a b) n = 0 := by
  rw [natProcessPhiMixing_twoStateLaw ha hb n, show 1 - a - b = 0 by linarith, abs_zero,
    zero_pow (by omega), mul_zero]

/-- When $a + b = 1$, $\alpha_X(n) = 0$ at every positive lag $n \ge 1$. -/
theorem natProcessAlphaMixing_twoStateLaw_eq_zero_of_add_eq_one (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a + b = 1) {n : ℕ} (hn : 1 ≤ n) :
    natProcessAlphaMixing (fun k (ω : ℕ → Bool) ↦ ω k) (twoStateLaw a b) n = 0 := by
  rw [natProcessAlphaMixing_twoStateLaw ha hb n, show 1 - a - b = 0 by linarith, abs_zero,
    zero_pow (by omega), mul_zero]

/-- When $a + b = 1$, past up to `t` and future from `t + n` are independent for $n \ge 1$. -/
theorem indep_natPastSigma_natFutureSigma_twoStateLaw_of_add_eq_one (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a + b = 1) (t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Indep (natPastSigma (fun k (ω : ℕ → Bool) ↦ ω k) t)
      (natFutureSigma (fun k (ω : ℕ → Bool) ↦ ω k) (t + n)) (twoStateLaw a b) := by
  have hP := isProbabilityMeasure_twoStateLaw ha hb
  refine phiMixing_eq_zero_iff_indep.mp (le_antisymm ?_ (phiMixing_nonneg _ _ _))
  exact (phiMixing_natPastSigma_natFutureSigma_le (fun k (ω : ℕ → Bool) ↦ ω k) (twoStateLaw a b) t
    n).trans_eq (natProcessPhiMixing_twoStateLaw_eq_zero_of_add_eq_one ha hb hab hn)

/-- When $a + b \ne 1$ and $a, b \in (0, 1)$, $\varphi_X(n) > 0$ for every $n \in \mathbb{N}$. -/
theorem natProcessPhiMixing_twoStateLaw_pos_of_add_ne_one (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a + b ≠ 1) (n : ℕ) :
    0 < natProcessPhiMixing (fun k (ω : ℕ → Bool) ↦ ω k) (twoStateLaw a b) n := by
  rw [natProcessPhiMixing_twoStateLaw ha hb n]
  exact mul_pos ((div_pos hb.1 (add_pos ha.1 hb.1)).trans_le (le_max_left _ _))
    (pow_pos (abs_pos.mpr fun h0 ↦ hab (by linarith)) n)

/-- When $a + b \ne 1$ and $a, b \in (0, 1)$, $\alpha_X(n) > 0$ for every $n \in \mathbb{N}$. -/
theorem natProcessAlphaMixing_twoStateLaw_pos_of_add_ne_one (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hab : a + b ≠ 1) (n : ℕ) :
    0 < natProcessAlphaMixing (fun k (ω : ℕ → Bool) ↦ ω k) (twoStateLaw a b) n := by
  rw [natProcessAlphaMixing_twoStateLaw ha hb n]
  exact mul_pos (div_pos (mul_pos ha.1 hb.1) (sq_pos_of_pos (add_pos ha.1 hb.1)))
    (pow_pos (abs_pos.mpr fun h0 ↦ hab (by linarith)) n)

end MixingCoefficients

/-! ### 5. Exact stationary union probability and lag-$d$ local overlap -/

section UnionAndLocalOverlap

private lemma measurableSet_piLE_biInter_Icc_compl (M : ℕ) :
    MeasurableSet[Filtration.piLE M] (⋂ k ∈ Finset.Icc 1 M, (twoStateEvent k)ᶜ) := by
  refine MeasurableSet.biInter (Finset.Icc 1 M).countable_toSet fun k hk ↦ ?_
  rw [twoStateEvent_compl_eq_preimage]
  exact (measurableSet_singleton false).preimage
    ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ Bool) k).mono
      (Filtration.mono _ (Finset.mem_Icc.mp hk).2) le_rfl)

variable {a b : ℝ}

/-- Exact stationary zero-run probability $\mathbb{P}(X_1 = \dots = X_N = 0) =
\frac{b}{a+b}(1 - a)^{N - 1}$ for $a, b \in (0, 1)$ and $N \ge 1$. -/
theorem twoStateLaw_real_biInter_Icc_compl (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    (twoStateLaw a b).real (⋂ k ∈ Finset.Icc 1 N, (twoStateEvent k)ᶜ) =
      (b / (a + b)) * (1 - a) ^ (N - 1) := by
  have hκ := isMarkovKernel_twoStateKernel ha hb
  have hπ := isProbabilityMeasure_twoStateStationary ha hb
  induction N, hN using Nat.le_induction with
  | base => simp [twoStateLaw_real_twoStateEvent_compl ha hb 1]
  | succ M hM ih =>
    set E : Set (ℕ → Bool) := ⋂ k ∈ Finset.Icc 1 M, (twoStateEvent k)ᶜ
    have hE_pi : MeasurableSet[Filtration.piLE M] E := measurableSet_piLE_biInter_Icc_compl M
    have hE_amb : MeasurableSet E := Filtration.le _ M _ hE_pi
    have hsplit : (⋂ k ∈ Finset.Icc 1 (M + 1), (twoStateEvent k)ᶜ) =
        E ∩ (fun ω : ℕ → Bool ↦ ω (M + 1)) ⁻¹' {false} := by
      ext ω
      simp only [E, Set.mem_iInter, Finset.mem_Icc, Set.mem_compl_iff, mem_twoStateEvent,
        Bool.not_eq_true, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ⟨fun k hk ↦ h k ⟨hk.1, hk.2.trans (Nat.le_succ M)⟩,
        h (M + 1) ⟨by omega, le_rfl⟩⟩, fun ⟨h1, h2⟩ k hk ↦ ?_⟩
      rcases eq_or_lt_of_le hk.2 with rfl | hlt
      · exact h2
      · exact h1 k ⟨hk.1, Nat.lt_succ_iff.mp hlt⟩
    have hωM : ∀ ω ∈ E, ω M = false := fun ω hω ↦ by
      simpa using Set.mem_iInter₂.mp hω M (Finset.mem_Icc.mpr ⟨hM, le_rfl⟩)
    have hstep : twoStateLaw a b (E ∩ (fun ω : ℕ → Bool ↦ ω (M + 1)) ⁻¹' {false}) =
        ENNReal.ofReal (1 - a) * twoStateLaw a b E := by
      rw [twoStateLaw_eq_markovChainLaw_of_isMarkovKernel,
        Measure.markovChainLaw_inter_preimage_eval_succ _ _ M hE_pi (measurableSet_singleton false),
        setLIntegral_congr_fun hE_amb
          (fun ω hω ↦ by rw [hωM ω hω, twoStateKernel_false_singleton_false]),
        setLIntegral_const]
    have hpow : (1 - a) ^ M = (1 - a) ^ (M - 1) * (1 - a) := by
      rw [← pow_succ, Nat.sub_add_cancel hM]
    rw [hsplit, measureReal_def, hstep, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith [ha.2]), ← measureReal_def, ih, Nat.add_sub_cancel, hpow]
    ring

/-- Exact stationary union probability $\mathbb{P}(\bigcup_{k=1}^N \{X_k = 1\}) =
1 - \frac{b}{a+b}(1 - a)^{N - 1}$ for $a, b \in (0, 1)$ and $N \ge 1$. -/
theorem twoStateLaw_real_biUnion_Icc (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    (twoStateLaw a b).real (⋃ k ∈ Finset.Icc 1 N, twoStateEvent k) =
      1 - (b / (a + b)) * (1 - a) ^ (N - 1) := by
  have hP := isProbabilityMeasure_twoStateLaw ha hb
  have hcompl : (⋃ k ∈ Finset.Icc 1 N, twoStateEvent k) =
      (⋂ k ∈ Finset.Icc 1 N, (twoStateEvent k)ᶜ)ᶜ := by ext ω; simp
  have hm : MeasurableSet (⋂ k ∈ Finset.Icc 1 N, (twoStateEvent k)ᶜ) :=
    MeasurableSet.biInter (Finset.Icc 1 N).countable_toSet fun k _ ↦
      (measurableSet_twoStateEvent k).compl
  rw [hcompl, probReal_compl_eq_one_sub hm, twoStateLaw_real_biInter_Icc_compl ha hb hN]

/-- Exact stationary lag-$d$ pairwise overlap probability
$\mathbb{P}(A_i \cap A_{i+d}) = \frac{a}{a+b}(\frac{a}{a+b} + \frac{b}{a+b}(1 - a - b)^d)$
for every $i, d \in \mathbb{N}$ when $a, b \in (0, 1)$. -/
theorem twoStateLaw_real_twoStateEvent_inter_add (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (i d : ℕ) :
    (twoStateLaw a b).real (twoStateEvent i ∩ twoStateEvent (i + d)) =
      (a / (a + b)) * (a / (a + b) + (b / (a + b)) * (1 - a - b) ^ d) := by
  have hmp : MeasurePreserving (shift Bool)^[i] (twoStateLaw a b) (twoStateLaw a b) :=
    (measurePreserving_shift_twoStateLaw ha hb).iterate i
  have hpre : (shift Bool)^[i] ⁻¹' (twoStateEvent 0 ∩ twoStateEvent d) =
      twoStateEvent i ∩ twoStateEvent (i + d) := by
    ext ω; simp [shift_iterate_apply, Nat.add_comm]
  have hm0d : MeasurableSet (twoStateEvent 0 ∩ twoStateEvent d) :=
    (measurableSet_twoStateEvent 0).inter (measurableSet_twoStateEvent d)
  rw [← hpre, measureReal_def, hmp.measure_preimage hm0d.nullMeasurableSet, ← measureReal_def,
    twoStateEvent_eq_preimage 0, twoStateEvent_eq_preimage d,
    twoStateLaw_real_preimage_zero_inter_eval ha hb d true {true},
    twoStateStationary_real_singleton_true ha hb,
    twoStateKernel_pow_true_real_singleton_true ha hb d]

end UnionAndLocalOverlap

end Papers.arxiv_2604_23791
