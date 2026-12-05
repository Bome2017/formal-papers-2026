module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Chen, "A Quantum/Classical Example
   Oracle Separation for Making Things Up", arXiv:2608.11648, https://arxiv.org/abs/2608.11648.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordReduction
public import CslibFrontier.Crypto.Computational.HardCore
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for "A Quantum/Classical Example Oracle Separation for Making Things Up"

This module formalizes Section 2 (`sec:preliminaries`) and Section 3.1 (`sec:sweke_context`)
of Kenny Chen, *A Quantum/Classical Example Oracle Separation for Making Things Up*
(`arXiv:2608.11648`):

* PAC learning of functions (`def:pac_learning_functions`), approximate generators, and
  PAC GEN learning of distributions (`def:pac_gen_learning`), connected to
  `Cslib.MachineLearning.PACLearning` and `Cslib.MachineLearning.UniformLearning`.
* Induced distributions and distribution classes (`def:distribution_class`).
* Total variation distance (`sec:tv_distance`), its event-supremum and overlap formulas
  (Lemma 2.1), reusing `Cslib.Probability.StatisticalDistance`.
* The `SAMPLE`, `QSAMPLE`, and `PEX` oracles (`def:oracles`), including the fact that
  measuring `QSAMPLE(D)` in the computational basis yields `SAMPLE(D)`.
* One-way functions/permutations (`def:one_way_function`), hardcore predicates
  (`def:hardcore_predicate`), and the Goldreich–Levin theorem
  (`thm:goldreich_hardcore_predicate`, `thm:hardness_of_inverting`), recalling the verified
  formalizations in `CslibFrontier.Crypto.Computational`.
* Sweke et al.'s theorem that uniform PAC function learnability implies PAC GEN distribution
  learnability (`thm:function_learnability_implies_distribution_learnability`) and their
  converse conjecture (`conj:function_hardness_implies_distribution_hardness`).
-/

public section

namespace Papers.arxiv_2608_11648

open Finset MeasureTheory Turing.MultiTapeTM
open Cslib Cslib.Probability Cslib.Quantum Cslib.Crypto Cslib.MachineLearning
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Distribution Classes (`def:distribution_class`) -/

/-- The distribution `D_f` induced by a function `f : (Fin n → Bool) → β`: uniform over
pairs `(x, f x)` with `x ∈ {0, 1}ⁿ` (`def:distribution_class`). -/
noncomputable def inducedDist {n : ℕ} {β : Type*} (f : (Fin n → Bool) → β) :
    PMF ((Fin n → Bool) × β) :=
  (PMF.uniformOfFintype (Fin n → Bool)).map fun x ↦ (x, f x)

/-- The distribution `D_f` on bit words of length `n + 1`, induced by a Boolean function
`f : List Bool → Bool` as `x ++ [f x]` for uniform `x` of length `n`. -/
noncomputable def inducedDistWord (n : ℕ) (f : List Bool → Bool) : PMF (List Bool) :=
  (Cslib.BitString.uniformList n).map fun x ↦ x ++ [f x]

/-- The distribution class `𝒟_𝒞 = {D_c | c ∈ 𝒞}` induced by a concept class `𝒞`
(`def:distribution_class`). -/
noncomputable def distributionClass {n : ℕ} {β : Type*} (C : Set ((Fin n → Bool) → β)) :
    Set (PMF ((Fin n → Bool) × β)) :=
  inducedDist '' C

/-- Point mass of `inducedDist f` at `(x, y)`: `2⁻ⁿ` when `y = f x`, and `0` otherwise. -/
theorem inducedDist_apply {n : ℕ} {β : Type*} [DecidableEq β]
    (f : (Fin n → Bool) → β) (x : Fin n → Bool) (y : β) :
    inducedDist f (x, y) = if y = f x then ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [inducedDist, PMF.map_apply]
  split_ifs with h
  · subst h
    rw [tsum_eq_single x]
    · simp [PMF.uniformOfFintype_apply]
    · intro x' hx'
      simp [hx'.symm]
  · rw [tsum_fintype]
    refine Finset.sum_eq_zero fun x' _ ↦ ?_
    have hne : (x, y) ≠ (x', f x') := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact h rfl
    simp [hne]

/-- Real point mass of `inducedDist f` at `(x, y)`. -/
theorem inducedDist_apply_toReal {n : ℕ} {β : Type*} [DecidableEq β]
    (f : (Fin n → Bool) → β) (x : Fin n → Bool) (y : β) :
    (inducedDist f (x, y)).toReal = if y = f x then ((2 : ℝ) ^ n)⁻¹ else 0 := by
  rw [inducedDist_apply]
  split_ifs <;> simp

/-- The first marginal of `inducedDist f` is the uniform distribution on `{0, 1}ⁿ`. -/
theorem inducedDist_map_fst {n : ℕ} {β : Type*} (f : (Fin n → Bool) → β) :
    (inducedDist f).map Prod.fst = PMF.uniformOfFintype (Fin n → Bool) := by
  rw [inducedDist, PMF.map_comp]
  exact PMF.map_id _

/-- Connection between `distributionClass` and `UniformLearning.uniformRealizable`: pushing
`inducedDist f` to a measure gives the uniform realizable family. -/
theorem toMeasure_mem_uniformRealizable_iff {n : ℕ}
    {C : PACLearning.ConceptClass (Fin n → Bool) Bool}
    {D : PMF ((Fin n → Bool) × Bool)} :
    D ∈ distributionClass C → D.toMeasure ∈ UniformLearning.uniformRealizable C := by
  rintro ⟨f, hf, rfl⟩
  exact ⟨f, hf, rfl⟩

/-! ### Total Variation Distance (`sec:tv_distance`, Lemma 2.1) -/

/-- Total variation distance between two PMFs on a finite domain `S`, reusing the canonical
statistical distance metric `Cslib.Probability.PMF.instMetricSpace` (`sec:tv_distance`). -/
noncomputable def tvDistPMF {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  dist p q

/-- `tvDistPMF` equals half the L1 distance (`sec:tv_distance`, second equality). -/
theorem tvDistPMF_eq_half_sum {α : Type*} [Fintype α] (p q : PMF α) :
    tvDistPMF p q = (1 / 2 : ℝ) * ∑ x : α, |(p x).toReal - (q x).toReal| := by
  rw [tvDistPMF, Cslib.Probability.PMF.dist_eq]
  ring

/-- `tvDistPMF` takes values in `[0, 1]`. -/
theorem tvDistPMF_mem_Icc {α : Type*} [Fintype α] (p q : PMF α) :
    tvDistPMF p q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨dist_nonneg, Cslib.Probability.PMF.dist_le_one p q⟩

/-- Total variation distance from a distribution to itself is `0`. -/
@[simp]
theorem tvDistPMF_self {α : Type*} [Fintype α] (p : PMF α) : tvDistPMF p p = 0 :=
  dist_self p

/-- Total variation distance is symmetric. -/
theorem tvDistPMF_comm {α : Type*} [Fintype α] (p q : PMF α) :
    tvDistPMF p q = tvDistPMF q p :=
  dist_comm p q

/-- Total variation distance is nonnegative. -/
theorem tvDistPMF_nonneg {α : Type*} [Fintype α] (p q : PMF α) : 0 ≤ tvDistPMF p q :=
  dist_nonneg

/-- Total variation distance is at most `1`. -/
theorem tvDistPMF_le_one {α : Type*} [Fintype α] (p q : PMF α) : tvDistPMF p q ≤ 1 :=
  Cslib.Probability.PMF.dist_le_one p q

/-- `tvDistPMF` equals the supremum of probability differences over all events `E ⊆ S`
(`sec:tv_distance`, first equality). -/
theorem tvDistPMF_eq_sSup_event {α : Type*} [Fintype α] (p q : PMF α) :
    tvDistPMF p q =
      sSup {r : ℝ | ∃ E : Set α,
        r = (p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal} := by
  classical
  set S : Set ℝ :=
    {r : ℝ | ∃ E : Set α, r = (p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal}
  have hne : S.Nonempty := ⟨0, ∅, by simp⟩
  have hbd : BddAbove S := by
    refine ⟨tvDistPMF p q, ?_⟩
    rintro r ⟨E, rfl⟩
    exact (le_abs_self _).trans
      (Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist p q E)
  apply le_antisymm
  · refine le_csSup hbd ?_
    refine ⟨{a | (q a).toReal < (p a).toReal}, ?_⟩
    rw [tvDistPMF, Cslib.Probability.PMF.dist_eq_sum_filter_lt,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : (q a).toReal < (p a).toReal <;> simp [h]
  · refine csSup_le hne ?_
    rintro r ⟨E, rfl⟩
    exact (le_abs_self _).trans (Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist p q E)

/-- **Lemma 2.1** (overlap identity for total variation distance, `main.tex:276-280`):
`TV(D₁, D₂) = 1 - ∑ x, min (D₁ x) (D₂ x)`. -/
theorem tvDistPMF_eq_one_sub_sum_min {α : Type*} [Fintype α] (p q : PMF α) :
    tvDistPMF p q = 1 - ∑ x : α, min (p x).toReal (q x).toReal := by
  have h := Cslib.Probability.PMF.sum_min_toReal p q
  rw [tvDistPMF]
  linarith

/-- Total variation distance between two induced distributions `D_f` and `D_h` equals the
disagreement probability `Pr_{x ∼ U}[h x ≠ f x]`. -/
theorem tvDistPMF_inducedDist_eq_prob_ne {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (f h : (Fin n → Bool) → β) :
    tvDistPMF (inducedDist f) (inducedDist h) =
      (#(univ.filter fun x : Fin n → Bool ↦ h x ≠ f x) : ℝ) / (2 : ℝ) ^ n := by
  rw [tvDistPMF_eq_one_sub_sum_min, Fintype.sum_prod_type]
  have hmin (x : Fin n → Bool) :
      ∑ y : β, min (inducedDist f (x, y)).toReal (inducedDist h (x, y)).toReal =
        if h x = f x then ((2 : ℝ) ^ n)⁻¹ else 0 := by
    simp only [inducedDist_apply_toReal]
    by_cases hfx : h x = f x
    · rw [ite_eq_left hfx, Finset.sum_eq_single (f x)]
      · simp [hfx]
      · intro y _ hy
        simp only [ite_eq_right hy, min_eq_left_iff]
        split_ifs <;> positivity
      · simp
    · rw [ite_eq_right hfx]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hyf : y = f x
      · subst hyf
        have hne : f x ≠ h x := Ne.symm hfx
        simp only [ite_true, ite_eq_right hne, min_eq_right_iff]
        positivity
      · simp only [ite_eq_right hyf, min_eq_left_iff]
        split_ifs <;> positivity
  simp_rw [hmin]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      (#(univ.filter fun x : Fin n → Bool ↦ h x = f x) : ℝ) +
        (#(univ.filter fun x : Fin n → Bool ↦ h x ≠ f x) : ℝ) = (2 : ℝ) ^ n := by
    have hnat := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
      (fun x ↦ h x = f x)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hnat
    exact_mod_cast hnat
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp
  linarith

/-- For Boolean functions, `TV(D_f, D_h)` equals `UniformLearning.uniformError f h`. -/
theorem tvDistPMF_inducedDist_eq_uniformError {n : ℕ}
    (f h : (Fin n → Bool) → Bool) :
    tvDistPMF (inducedDist f) (inducedDist h) = UniformLearning.uniformError f h := by
  rw [tvDistPMF_inducedDist_eq_prob_ne, UniformLearning.uniformError]
  simp only [Fintype.card_fin, hammingDist]

/-! ### Oracles: `SAMPLE`, `QSAMPLE`, and `PEX` (`def:oracles`) -/

/-- The `SAMPLE` oracle (`def:oracles`, item 1): `m` independent draws from `D`. -/
@[expose] noncomputable def sampleOracle {α : Type*} [Finite α] (D : PMF α) (m : ℕ) :
    PMF (Fin m → α) :=
  Cslib.Probability.PMF.pi fun _ ↦ D

/-- Mapping a distribution `D` through `f` pushes forward `sampleOracle` coordinatewise. -/
theorem sampleOracle_map {α β : Type*} [Finite α] [Finite β] (D : PMF α) (f : α → β) (m : ℕ) :
    sampleOracle (D.map f) m = (sampleOracle D m).map (fun S i ↦ f (S i)) :=
  Cslib.Probability.PMF.pi_map (fun _ ↦ D) (fun _ ↦ f)

/-- `m` independent draws from the uniform distribution on `α` are uniform on `Fin m → α`. -/
theorem sampleOracle_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (m : ℕ) :
    sampleOracle (PMF.uniformOfFintype α) m = PMF.uniformOfFintype (Fin m → α) :=
  Cslib.Probability.PMF.pi_uniformOfFintype

/-- The `QSAMPLE` quantum example state (`def:oracles`, item 2):
`∑ x, √(D x) |x⟩ ∈ ℂ^α`. -/
noncomputable def qsampleState {α : Type*} (D : PMF α) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun x ↦ ((Real.sqrt (D x).toReal : ℝ) : ℂ)

/-- Amplitude of `qsampleState D` at basis state `x`. -/
theorem qsampleState_apply {α : Type*} (D : PMF α) (x : α) :
    (qsampleState D).ofLp x = ((Real.sqrt (D x).toReal : ℝ) : ℂ) := by
  rfl

/-- `qsampleState D` is a unit vector in `EuclideanSpace ℂ α`. -/
theorem norm_qsampleState {α : Type*} [Fintype α] (D : PMF α) :
    ‖qsampleState D‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hterm (x : α) : ‖(qsampleState D).ofLp x‖ ^ 2 = (D x).toReal := by
    rw [qsampleState_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg]
  simp_rw [hterm]
  exact Cslib.Probability.PMF.sum_toReal D

/-- Measuring `QSAMPLE(D)` in the computational basis produces the exact distribution `D`
(Footnote 2 of `main.tex:292`). -/
theorem measure_qsampleState {α : Type*} [Fintype α] (D : PMF α) :
    Cslib.Quantum.measure (qsampleState D) (norm_qsampleState D) = D := by
  ext x
  rw [Cslib.Quantum.measure_apply, qsampleState_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (D.apply_ne_top x)]

/-- The `PEX` random example oracle (`def:oracles`, item 3): draw `x ∼ D` and return
`(x, f x)`. -/
noncomputable def pexOracle {α β : Type*} (D : PMF α) (f : α → β) : PMF (α × β) :=
  D.map fun x ↦ (x, f x)

/-- Under the uniform distribution on `{0, 1}ⁿ`, `PEX(U_n, f)` is identical to `inducedDist f`. -/
theorem pexOracle_uniform_eq_inducedDist {n : ℕ} {β : Type*} (f : (Fin n → Bool) → β) :
    pexOracle (PMF.uniformOfFintype (Fin n → Bool)) f = inducedDist f := by
  rfl

/-! ### PAC Learning and PAC GEN Learning (`def:pac_learning_functions`, `def:pac_gen_learning`) -/

/-- A distribution `D'` is a `(d, ε)`-approximate generator for `D` (`main.tex:246-248`). -/
@[expose] def IsApproxGenerator {α : Type*} (d : PMF α → PMF α → ℝ) (ε : ℝ) (D D' : PMF α) :
    Prop :=
  d D D' ≤ ε

/-- Constructor for `IsApproxGenerator` from a distance bound `d D D' ≤ ε`. -/
theorem isApproxGenerator_of_le {α : Type*} {d : PMF α → PMF α → ℝ} {ε : ℝ} {D D' : PMF α}
    (h : d D D' ≤ ε) : IsApproxGenerator d ε D D' :=
  h

/-- A randomized learner `A` from `m` i.i.d. `PEX(U_n, c)` examples is an `(ε, δ)`-uniform PAC
learner for `C` (`def:pac_learning_functions`), generalizing `UniformLearning.Learns` to
randomized learners outputting a distribution over hypotheses. -/
@[expose] def IsUniformRPACLearner {n m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (A : (Fin m → (Fin n → Bool) × β) → PMF ((Fin n → Bool) → β))
    (C : Set ((Fin n → Bool) → β)) (ε δ : ℝ) : Prop :=
  ∀ c ∈ C,
    (((sampleOracle (pexOracle (PMF.uniformOfFintype (Fin n → Bool)) c) m).bind A).toOuterMeasure
      {h | ε < (#(univ.filter fun x : Fin n → Bool ↦ h x ≠ c x) : ℝ) / (2 : ℝ) ^ n}).toReal ≤ δ

/-- A deterministic learner in `UniformLearning.Learns` is a randomized uniform PAC learner
with `A S = PMF.pure (L S)`. -/
theorem uniformLearning_learns_to_isUniformRPACLearner {n m : ℕ}
    {L : PACLearning.Learner (Fin n → Bool) Bool m}
    {C : PACLearning.ConceptClass (Fin n → Bool) Bool} {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hL : UniformLearning.Learns L C ε δ) :
    IsUniformRPACLearner (fun S ↦ PMF.pure (L S)) C ε δ := by
  intro c hc
  have h1 := hL c hc
  rw [UniformLearning.uniformExamples_eq_pi] at h1
  have heq :
      (sampleOracle (pexOracle (PMF.uniformOfFintype (Fin n → Bool)) c) m).bind
          (fun S ↦ PMF.pure (L S)) =
        (Cslib.Probability.PMF.pi fun _ : Fin m ↦
          (PMF.uniformOfFintype (Fin n → Bool)).map fun x ↦ (x, c x)).map L := by
    rfl
  rw [heq, PMF.toOuterMeasure_map_apply]
  have hpre :
      L ⁻¹' {h | ε < (#(univ.filter fun x : Fin n → Bool ↦ h x ≠ c x) : ℝ) / (2 : ℝ) ^ n} =
        {S | ε < UniformLearning.uniformError c (L S)} := by
    ext S
    simp [UniformLearning.uniformError, hammingDist]
  rw [hpre]
  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hδ).mp h1

/-- A randomized algorithm `A` taking `m` i.i.d. `SAMPLE(D)` examples and outputting a
generator description `γ : Γ` (with semantics `gen : Γ → PMF α`) is an
`(ε, δ, SAMPLE, d)`-PAC GEN-learner for a distribution class `𝒟` (`def:pac_gen_learning`). -/
@[expose] def IsPACGenLearner {α Γ : Type*} [Finite α] {m : ℕ}
    (d : PMF α → PMF α → ℝ) (gen : Γ → PMF α)
    (A : (Fin m → α) → PMF Γ) (𝒟 : Set (PMF α)) (ε δ : ℝ) : Prop :=
  ∀ D ∈ 𝒟,
    (((sampleOracle D m).bind A).toOuterMeasure {γ | ¬ IsApproxGenerator d ε D (gen γ)}).toReal ≤ δ

/-! ### Sweke et al. Theorem 3.1 and Conjecture 3.1 (`sec:sweke_context`) -/

/-- **Theorem 3.1** (Function Learnability Implies Distribution Generation, Sweke et al. 2021,
`thm:function_learnability_implies_distribution_learnability`, `main.tex:327-329`):
If a concept class `C` is `(ε, δ)`-PAC learnable under the uniform distribution using `m`
`PEX` examples, then the induced distribution class `𝒟_C` is `(ε, δ)`-PAC GEN-learnable with
respect to the `SAMPLE` oracle and total variation distance using the same `m` samples, by
running the learner on `SAMPLE(D_c)` and outputting the exact generator `D_h` of its
hypothesis `h`. -/
theorem function_learnability_implies_distribution_generation
    {n m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    {A : (Fin m → (Fin n → Bool) × β) → PMF ((Fin n → Bool) → β)}
    {C : Set ((Fin n → Bool) → β)} {ε δ : ℝ}
    (hA : IsUniformRPACLearner A C ε δ) :
    IsPACGenLearner tvDistPMF inducedDist A (distributionClass C) ε δ := by
  rintro D ⟨c, hc, rfl⟩
  have hhc := hA c hc
  rw [pexOracle_uniform_eq_inducedDist] at hhc
  convert hhc using 3
  ext h
  simp only [Set.mem_ofPred_eq, IsApproxGenerator, not_le,
    tvDistPMF_inducedDist_eq_prob_ne]

/-- **Conjecture 3.1** (Sweke et al. 2021, `conj:function_hardness_implies_distribution_hardness`,
`main.tex:331-333`): formulated as a `Prop` parameterized by a family of concept classes and
efficiency predicates `EfficientPACLearn` and `EfficientPACGen`. Section 3.2 refutes this
implication relative to a one-way permutation oracle. -/
def SwekeFunctionHardnessImpliesDistHardness {ι : Type*}
    (EfficientPACLearn : ι → Prop) (EfficientPACGen : ι → Prop) : Prop :=
  ∀ i : ι, ¬ EfficientPACLearn i → ¬ EfficientPACGen i

/-! ### One-Way Functions, Hardcore Predicates & Goldreich–Levin (`main.tex:294-322`) -/

/-- One-way function (`def:one_way_function`), recalling `Cslib.Crypto.OneWay`. -/
public abbrev OneWayFunction := Cslib.Crypto.OneWay

/-- One-way permutation (`def:one_way_function`), recalling `Cslib.Crypto.OneWayPermutation`. -/
public abbrev OneWayPermutation := Cslib.Crypto.OneWayPermutation

/-- Hardcore predicate (`def:hardcore_predicate`), recalling `Cslib.Crypto.HardCore`. -/
public abbrev HardcorePredicate := Cslib.Crypto.HardCore

/-- **Theorem 2.1** (`thm:goldreich_hardcore_predicate`, Goldreich Theorem 2.5.2,
`main.tex:315-317`): for any one-way function `f`, the inner-product predicate on the padded
pair `(f(x), r)` is a hardcore predicate. Directly recalls
`Cslib.Crypto.GoldreichLevin.padded_hardCore`. -/
theorem goldreich_hardcore_predicate {f : List Bool → List Bool} (hf : OneWayFunction f) :
    HardcorePredicate (GoldreichLevin.paddedFunction f) GoldreichLevin.paddedPredicate :=
  GoldreichLevin.padded_hardCore hf

/-- **Theorem 2.2** (Goldreich–Levin, `thm:hardness_of_inverting`, `main.tex:319-321`):
concrete polynomial-time reduction from predicting `⟨x, r⟩` given `(f(x), r)` to inverting
`f`. Directly recalls `Cslib.Crypto.GoldreichLevin.exists_word_reduction`. -/
theorem goldreich_levin_reduction (f : List Bool → List Bool) (adversary : Distinguisher)
    (hPPT : IsPPT encBool adversary) :
    ∃ (c d : ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool),
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦ evaluate p.1 p.2)
        (Turing.MultiTapeTM.encPair
          (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBool ∧
      ∀ degree n,
        |(ProbComp.eval (GoldreichLevin.parityPredictionGame f adversary n) true).toReal - 1 / 2| ≤
          1 / (GoldreichLevin.precision degree n : ℝ) +
            8 * (ProbComp.eval (inversionGame f
              (GoldreichLevin.wordInverter f evaluate c d degree) n) true).toReal :=
  GoldreichLevin.exists_word_reduction f adversary hPPT

/-- Asymptotic form of Goldreich–Levin (`thm:hardness_of_inverting`): for any one-way
function `f`, every uniform PPT predictor has negligible advantage in predicting `⟨x, r⟩`
from `(f(x), r)`. Directly recalls `Cslib.Crypto.GoldreichLevin.negligible_parityPrediction`. -/
theorem goldreich_levin_negligible {f : List Bool → List Bool} (hf : OneWayFunction f)
    (adversary : Distinguisher) (hPPT : IsPPT encBool adversary) :
    Negligible (fun n ↦ Game.guessingAdvantage
      (ProbComp.eval (GoldreichLevin.parityPredictionGame f adversary n))) :=
  GoldreichLevin.negligible_parityPrediction hf adversary hPPT

end Papers.arxiv_2608_11648
