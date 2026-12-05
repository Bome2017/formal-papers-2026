module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Song, Haotian Xu, Xikun Zhang,
   Lidong Bing, "Bellman Policy Optimization", arXiv:2609.15987 (v1),
   https://arxiv.org/abs/2609.15987v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.ProbabilityMassFunction.Finite
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Foundational Definitions for Bellman Policy Optimization

This module introduces the shared foundational types, token-sequence slice notation, episodic
generation states, canonical `PMF`-based policy and expectation APIs (including real-mass helpers
`pmf_toReal_nonneg`, `pmf_toReal_le_one`, `pmf_toReal_pos_iff`, `pmf_toReal_eq_zero_iff`,
`pmf_mem_support_iff_toReal_pos`, and `pmf_ext_toReal`), and Kullback-Leibler divergence bridges
between `InformationTheory.klDiv` and `InformationTheory.discreteKLDiv` for
*Bellman Policy Optimization* (`arXiv:2609.15987v1`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_15987

/-! ### Token Sequence Slice Notation and Episodic States -/

/-- The strict prefix of a token sequence `y` of length `t`, corresponding to `y_{< t}`. -/
def prefixLt {V : Type*} (y : List V) (t : ℕ) : List V := y.take t

/-- Unfolding lemma for `prefixLt`. -/
theorem prefixLt_def {V : Type*} (y : List V) (t : ℕ) : prefixLt y t = y.take t := by
  rw [prefixLt]

/-- The strict prefix at step `0` is empty. -/
@[simp]
theorem prefixLt_zero {V : Type*} (y : List V) : prefixLt y 0 = [] := by
  simp [prefixLt_def]

/-- The strict prefix at `y.length` is all of `y`. -/
@[simp]
theorem prefixLt_length {V : Type*} (y : List V) : prefixLt y y.length = y := by
  simp [prefixLt_def]

/-- The inclusive prefix of a token sequence `y` up to index `t`, corresponding to `y_{\le t}`. -/
def prefixLe {V : Type*} (y : List V) (t : ℕ) : List V := y.take (t + 1)

/-- Unfolding lemma for `prefixLe`. -/
theorem prefixLe_def {V : Type*} (y : List V) (t : ℕ) : prefixLe y t = y.take (t + 1) := by
  rw [prefixLe]

/-- Appending the `t`-th token to `prefixLt y t` produces `prefixLe y t`. -/
theorem prefixLe_eq_prefixLt_append {V : Type*} (y : List V) (t : ℕ) (ht : t < y.length) :
    prefixLe y t = prefixLt y t ++ [y[t]] := by
  rw [prefixLe_def, prefixLt_def, List.take_succ_eq_append_getElem ht]

/-- The suffix of a token sequence `y` starting at index `t`, corresponding to `y_{\ge t}`. -/
def suffixGe {V : Type*} (y : List V) (t : ℕ) : List V := y.drop t

/-- Unfolding lemma for `suffixGe`. -/
theorem suffixGe_def {V : Type*} (y : List V) (t : ℕ) : suffixGe y t = y.drop t := by
  rw [suffixGe]

/-- The suffix starting at index `0` is all of `y`. -/
@[simp]
theorem suffixGe_zero {V : Type*} (y : List V) : suffixGe y 0 = y := by
  simp [suffixGe_def]

/-- The suffix starting at `y.length` is empty. -/
@[simp]
theorem suffixGe_length {V : Type*} (y : List V) : suffixGe y y.length = [] := by
  simp [suffixGe_def]

/-- Concatenating `prefixLt y t` and `suffixGe y t` recovers `y`. -/
@[simp]
theorem prefixLt_append_suffixGe {V : Type*} (y : List V) (t : ℕ) :
    prefixLt y t ++ suffixGe y t = y := by
  rw [prefixLt_def, suffixGe_def, List.take_append_drop]

/-- The contiguous token subsequence from index `t` through `u` inclusive (`y_{t:u}`). -/
def subseq {V : Type*} (y : List V) (t u : ℕ) : List V := (y.drop t).take (u + 1 - t)

/-- Unfolding lemma for `subseq`. -/
theorem subseq_def {V : Type*} (y : List V) (t u : ℕ) :
    subseq y t u = (y.drop t).take (u + 1 - t) := by
  rw [subseq]

/-- An episodic autoregressive generation state consisting of a prompt `x` and a generated
token prefix `y_{< t}`. -/
@[ext]
structure State (V : Type*) where
  /-- The prompt token sequence `x`. -/
  prompt : List V
  /-- The generated response prefix `y_{< t}`. -/
  prefixTokens : List V
  deriving DecidableEq

/-- The full token sequence `x ⊕ y_{< t}` represented by a generation state. -/
def State.tokens {V : Type*} (s : State V) : List V := s.prompt ++ s.prefixTokens

/-- Unfolding lemma for `State.tokens`. -/
theorem State.tokens_def {V : Type*} (s : State V) : s.tokens = s.prompt ++ s.prefixTokens := by
  rw [State.tokens]

/-- The initial generation state for a prompt `x` with an empty response prefix. -/
def State.initial {V : Type*} (x : List V) : State V := ⟨x, []⟩

/-- The prompt of `State.initial x` is `x`. -/
@[simp]
theorem State.initial_prompt {V : Type*} (x : List V) : (State.initial x).prompt = x := by
  rw [State.initial]

/-- The response prefix of `State.initial x` is empty. -/
@[simp]
theorem State.initial_prefixTokens {V : Type*} (x : List V) :
    (State.initial x).prefixTokens = [] := by
  rw [State.initial]

/-- The full token sequence of `State.initial x` is `x`. -/
@[simp]
theorem State.initial_tokens {V : Type*} (x : List V) : (State.initial x).tokens = x := by
  simp [State.tokens_def]

/-- Advancing a generation state by appending a single token `v` to its response prefix. -/
def State.step {V : Type*} (s : State V) (v : V) : State V := ⟨s.prompt, s.prefixTokens ++ [v]⟩

/-- Stepping a state preserves its prompt. -/
@[simp]
theorem State.step_prompt {V : Type*} (s : State V) (v : V) :
    (s.step v).prompt = s.prompt := by
  rw [State.step]

/-- Stepping a state appends the new token to its response prefix. -/
@[simp]
theorem State.step_prefixTokens {V : Type*} (s : State V) (v : V) :
    (s.step v).prefixTokens = s.prefixTokens ++ [v] := by
  rw [State.step]

/-- Stepping a state appends the new token to its full token sequence. -/
@[simp]
theorem State.step_tokens {V : Type*} (s : State V) (v : V) :
    (s.step v).tokens = s.tokens ++ [v] := by
  simp [State.tokens_def, List.append_assoc]

/-- The episodic generation state `s_t = (x, y_{< t})` at step `t` along response `y`. -/
def State.atStep {V : Type*} (x y : List V) (t : ℕ) : State V := ⟨x, prefixLt y t⟩

/-- The prompt of `State.atStep x y t` is `x`. -/
@[simp]
theorem State.atStep_prompt {V : Type*} (x y : List V) (t : ℕ) :
    (State.atStep x y t).prompt = x := by
  rw [State.atStep]

/-- The response prefix of `State.atStep x y t` is `prefixLt y t`. -/
@[simp]
theorem State.atStep_prefixTokens {V : Type*} (x y : List V) (t : ℕ) :
    (State.atStep x y t).prefixTokens = prefixLt y t := by
  rw [State.atStep]

/-- At step `0`, `State.atStep x y 0` is the initial state for `x`. -/
@[simp]
theorem State.atStep_zero {V : Type*} (x y : List V) :
    State.atStep x y 0 = State.initial x :=
  State.ext (by simp) (by simp)

/-- At step `y.length`, `State.atStep x y y.length` has prompt `x` and full response `y`. -/
@[simp]
theorem State.atStep_length {V : Type*} (x y : List V) :
    State.atStep x y y.length = ⟨x, y⟩ :=
  State.ext (by simp) (by simp)

/-- Advancing from step `t` to `t + 1` along `y` appends `y[t]`. -/
theorem State.atStep_succ {V : Type*} (x y : List V) (t : ℕ) (ht : t < y.length) :
    State.atStep x y (t + 1) = (State.atStep x y t).step y[t] := by
  refine State.ext (by simp) ?_
  simp only [State.atStep_prefixTokens, State.step_prefixTokens, prefixLt_def]
  exact List.take_succ_eq_append_getElem ht

/-- For `t ≤ y₁.length`, the state along `y₁ ++ y₂` at step `t` agrees with that along `y₁`. -/
theorem State.atStep_append_left {V : Type*} (x y₁ y₂ : List V) (t : ℕ) (ht : t ≤ y₁.length) :
    State.atStep x (y₁ ++ y₂) t = State.atStep x y₁ t := by
  refine State.ext (by simp) ?_
  simp only [State.atStep_prefixTokens, prefixLt_def]
  exact List.take_append_of_le_length ht

/-- At step `y₁.length + t` along `y₁ ++ y₂`, the prefix is `y₁ ++ prefixLt y₂ t`. -/
theorem State.atStep_append_right {V : Type*} (x y₁ y₂ : List V) (t : ℕ) :
    State.atStep x (y₁ ++ y₂) (y₁.length + t) = ⟨x, y₁ ++ prefixLt y₂ t⟩ := by
  refine State.ext (by simp) ?_
  simp only [State.atStep_prefixTokens, prefixLt_def, List.take_append, Nat.add_sub_cancel_left]
  rw [List.take_of_length_le (Nat.le_add_right y₁.length t)]

/-! ### Canonical `PMF` Expectation, Real-Valued Mass, and Policies -/

/-- The real-valued mass of a `PMF` at any element is nonnegative. -/
theorem pmf_toReal_nonneg {V : Type*} (p : PMF V) (v : V) : 0 ≤ (p v).toReal :=
  ENNReal.toReal_nonneg

/-- The real-valued mass of a `PMF` at any element is at most `1`. -/
theorem pmf_toReal_le_one {V : Type*} (p : PMF V) (v : V) : (p v).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one v)

/-- The real-valued mass `(p v).toReal` is positive if and only if `p v ≠ 0`. -/
theorem pmf_toReal_pos_iff {V : Type*} (p : PMF V) (v : V) : 0 < (p v).toReal ↔ p v ≠ 0 := by
  rw [ENNReal.toReal_pos_iff, pos_iff_ne_zero]
  exact and_iff_left (lt_top_iff_ne_top.mpr (p.apply_ne_top v))

/-- The real-valued mass `(p v).toReal` vanishes if and only if `p v = 0`. -/
theorem pmf_toReal_eq_zero_iff {V : Type*} (p : PMF V) (v : V) : (p v).toReal = 0 ↔ p v = 0 := by
  rw [ENNReal.toReal_eq_zero_iff]
  exact or_iff_left (p.apply_ne_top v)

/-- An element belongs to `p.support` if and only if its real-valued mass is positive. -/
theorem pmf_mem_support_iff_toReal_pos {V : Type*} (p : PMF V) (v : V) :
    v ∈ p.support ↔ 0 < (p v).toReal := by
  rw [p.mem_support_iff, pmf_toReal_pos_iff]

/-- Two `PMF`s are equal if their real-valued masses coincide pointwise. -/
theorem pmf_ext_toReal {V : Type*} {p q : PMF V} (h : ∀ v, (p v).toReal = (q v).toReal) :
    p = q := by
  ext v
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top v) (q.apply_ne_top v)).mp (h v)

/-- Expectation of a real-valued function under a `PMF` on a finite type. -/
noncomputable def expectPMF {V : Type*} [Fintype V] (p : PMF V) (g : V → ℝ) : ℝ :=
  ∑ v, (p v).toReal * g v

/-- Unfolding lemma for `expectPMF`. -/
theorem expectPMF_def {V : Type*} [Fintype V] (p : PMF V) (g : V → ℝ) :
    expectPMF p g = ∑ v, (p v).toReal * g v := by
  rw [expectPMF]

/-- The expectation of a constant function under a `PMF` equals that constant. -/
@[simp]
theorem expectPMF_const {V : Type*} [Fintype V] (p : PMF V) (c : ℝ) :
    expectPMF p (fun _ ↦ c) = c := by
  rw [expectPMF_def, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]

/-- Expectation under a `PMF` is additive. -/
theorem expectPMF_add {V : Type*} [Fintype V] (p : PMF V) (f g : V → ℝ) :
    expectPMF p (fun v ↦ f v + g v) = expectPMF p f + expectPMF p g := by
  simp only [expectPMF_def, mul_add, Finset.sum_add_distrib]

/-- Expectation under a `PMF` preserves subtraction. -/
theorem expectPMF_sub {V : Type*} [Fintype V] (p : PMF V) (f g : V → ℝ) :
    expectPMF p (fun v ↦ f v - g v) = expectPMF p f - expectPMF p g := by
  simp only [expectPMF_def, mul_sub, Finset.sum_sub_distrib]

/-- Expectation under a `PMF` commutes with scalar multiplication. -/
theorem expectPMF_smul {V : Type*} [Fintype V] (p : PMF V) (c : ℝ) (g : V → ℝ) :
    expectPMF p (fun v ↦ c * g v) = c * expectPMF p g := by
  rw [expectPMF_def, expectPMF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- Two functions agreeing on the support of `p` have the same expectation under `p`. -/
theorem expectPMF_congr {V : Type*} [Fintype V] (p : PMF V) {f g : V → ℝ}
    (h : ∀ v ∈ p.support, f v = g v) : expectPMF p f = expectPMF p g := by
  rw [expectPMF_def, expectPMF_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ p.support
  · rw [h v hv]
  · have hp0 : (p v).toReal = 0 :=
      (pmf_toReal_eq_zero_iff p v).mpr (by simpa [p.mem_support_iff] using hv)
    simp [hp0]

/-- Expectation under `p` reduces to a sum over any finset containing the support of `p`. -/
theorem expectPMF_eq_sum_of_support_subset {V : Type*} [Fintype V] (p : PMF V) (g : V → ℝ)
    (s : Finset V) (hs : ∀ v ∈ p.support, v ∈ s) :
    expectPMF p g = ∑ v ∈ s, (p v).toReal * g v := by
  rw [expectPMF_def]
  refine (Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ ?_).symm
  have hp0 : (p v).toReal = 0 := by
    rw [pmf_toReal_eq_zero_iff]
    by_contra hne
    exact hv (hs v ((p.mem_support_iff v).mpr hne))
  simp [hp0]

/-- Expectation under `p` equals the sum restricted to the finite support of `p`. -/
theorem expectPMF_eq_sum_support {V : Type*} [Fintype V] (p : PMF V) (g : V → ℝ) :
    expectPMF p g = ∑ v ∈ (Set.toFinite p.support).toFinset, (p v).toReal * g v :=
  expectPMF_eq_sum_of_support_subset p g _ fun _ hv ↦ (Set.Finite.mem_toFinset _).mpr hv

/-- Construct a `PMF` on a finite type from a nonnegative real-valued function summing to `1`. -/
noncomputable def pmfOfReal {V : Type*} [Fintype V] (f : V → ℝ)
    (hnn : ∀ v, 0 ≤ f v) (hsum : ∑ v, f v = 1) : PMF V :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (f v)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hnn v), hsum, ENNReal.ofReal_one]

/-- Pointwise evaluation of `pmfOfReal` in `ℝ≥0∞`. -/
@[simp]
theorem pmfOfReal_apply {V : Type*} [Fintype V] (f : V → ℝ)
    (hnn : ∀ v, 0 ≤ f v) (hsum : ∑ v, f v = 1) (v : V) :
    pmfOfReal f hnn hsum v = ENNReal.ofReal (f v) := by
  rw [pmfOfReal, PMF.ofFintype_apply]

/-- Pointwise real-valued mass of `pmfOfReal`. -/
theorem pmfOfReal_toReal {V : Type*} [Fintype V] (f : V → ℝ)
    (hnn : ∀ v, 0 ≤ f v) (hsum : ∑ v, f v = 1) (v : V) :
    (pmfOfReal f hnn hsum v).toReal = f v := by
  rw [pmfOfReal_apply, ENNReal.toReal_ofReal (hnn v)]

/-- Positivity of `f v` characterizes nonzero mass of `pmfOfReal f hnn hsum` at `v`. -/
theorem pmfOfReal_apply_pos_iff {V : Type*} [Fintype V] (f : V → ℝ)
    (hnn : ∀ v, 0 ≤ f v) (hsum : ∑ v, f v = 1) (v : V) :
    0 < f v ↔ pmfOfReal f hnn hsum v ≠ 0 := by
  rw [← pmf_toReal_pos_iff, pmfOfReal_toReal]

/-- An autoregressive language-model policy assigns a token `PMF` to every generation state. -/
abbrev Policy (V : Type*) := State V → PMF V

/-- Policy `π` is absolutely continuous with respect to `μ` if at every state `s` the support of
`π s` is contained in the support of `μ s`. -/
def Policy.AbsContinuous {V : Type*} (π μ : Policy V) : Prop :=
  ∀ s, (π s).support ⊆ (μ s).support

/-- Unfolding lemma for `Policy.AbsContinuous`. -/
theorem Policy.absContinuous_def {V : Type*} (π μ : Policy V) :
    π.AbsContinuous μ ↔ ∀ s, (π s).support ⊆ (μ s).support := Iff.rfl

/-- Pointwise zero-mass characterization of policy absolute continuity. -/
theorem Policy.absContinuous_iff {V : Type*} (π μ : Policy V) :
    π.AbsContinuous μ ↔ ∀ s v, μ s v = 0 → π s v = 0 := by
  rw [Policy.absContinuous_def]
  constructor
  · intro h s v hμ
    by_contra hπ
    exact ((μ s).mem_support_iff v).mp (h s (((π s).mem_support_iff v).mpr hπ)) hμ
  · intro h s v hv
    rw [(μ s).mem_support_iff]
    intro hμ
    exact ((π s).mem_support_iff v).mp hv (h s v hμ)

/-- Real-valued zero-mass characterization of policy absolute continuity. -/
theorem Policy.absContinuous_iff_toReal {V : Type*} (π μ : Policy V) :
    π.AbsContinuous μ ↔ ∀ s v, (μ s v).toReal = 0 → (π s v).toReal = 0 := by
  rw [Policy.absContinuous_iff]
  simp only [pmf_toReal_eq_zero_iff]

/-- Every policy is absolutely continuous with respect to itself. -/
@[simp]
theorem Policy.absContinuous_refl {V : Type*} (π : Policy V) : π.AbsContinuous π :=
  fun _ ↦ Set.Subset.rfl

/-- Policy absolute continuity is transitive. -/
theorem Policy.absContinuous_trans {V : Type*} {π₁ π₂ π₃ : Policy V}
    (h₁₂ : π₁.AbsContinuous π₂) (h₂₃ : π₂.AbsContinuous π₃) : π₁.AbsContinuous π₃ :=
  fun s ↦ (h₁₂ s).trans (h₂₃ s)

/-- Under `π.AbsContinuous μ`, positive mass under `π` implies positive mass under `μ`. -/
theorem Policy.pos_of_pos_of_absContinuous {V : Type*} {π μ : Policy V}
    (h : π.AbsContinuous μ) {s : State V} {v : V} (hv : 0 < (π s v).toReal) :
    0 < (μ s v).toReal :=
  (pmf_mem_support_iff_toReal_pos (μ s) v).mp
    (h s ((pmf_mem_support_iff_toReal_pos (π s) v).mpr hv))

/-! ### Canonical `PMF` Kullback-Leibler Divergence -/

/-- Extended-nonnegative Kullback-Leibler divergence `D_KL(p ‖ q)` between two `PMF`s,
defined via canonical `InformationTheory.klDiv` on the discrete measurable space `⊤`. -/
noncomputable def pmfKL {V : Type*} (p q : PMF V) : ENNReal :=
  @InformationTheory.klDiv V ⊤ (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q)

/-- Unfolding lemma for `pmfKL`. -/
theorem pmfKL_def {V : Type*} (p q : PMF V) :
    pmfKL p q = @InformationTheory.klDiv V ⊤ (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q) := by
  rw [pmfKL]

/-- Real-valued Kullback-Leibler divergence between two `PMF`s on a finite type, defined via
canonical `InformationTheory.discreteKLDiv`. -/
noncomputable def pmfKLReal {V : Type*} [Fintype V] (p q : PMF V) : ℝ :=
  InformationTheory.discreteKLDiv (fun v ↦ (p v).toReal) (fun v ↦ (q v).toReal)

/-- Unfolding lemma for `pmfKLReal`. -/
theorem pmfKLReal_def {V : Type*} [Fintype V] (p q : PMF V) :
    pmfKLReal p q =
      InformationTheory.discreteKLDiv (fun v ↦ (p v).toReal) (fun v ↦ (q v).toReal) := by
  rw [pmfKLReal]

/-- Sum formula for `pmfKLReal`. -/
theorem pmfKLReal_eq_sum {V : Type*} [Fintype V] (p q : PMF V) :
    pmfKLReal p q = ∑ v, (p v).toReal * Real.log ((p v).toReal / (q v).toReal) := by
  rw [pmfKLReal_def, InformationTheory.discreteKLDiv_eq_sum]

/-- Measure absolute continuity on the discrete measurable space `⊤` is equivalent to support
inclusion of the underlying `PMF`s. -/
theorem pmf_toMeasure_ac_iff {V : Type*} (p q : PMF V) :
    @MeasureTheory.Measure.AbsolutelyContinuous V ⊤ (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q) ↔
      p.support ⊆ q.support := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  constructor
  · intro hac v hv
    rw [q.mem_support_iff]
    intro hq0
    have hq_sing : q.toMeasure {v} = 0 := by
      rw [q.toMeasure_apply_singleton v (MeasurableSet.singleton v), hq0]
    have hp_sing : p.toMeasure {v} = 0 := hac hq_sing
    rw [p.toMeasure_apply_singleton v (MeasurableSet.singleton v)] at hp_sing
    exact (p.mem_support_iff v).mp hv hp_sing
  · intro hsub s hqs
    have hs : MeasurableSet s := trivial
    have hdisj_q : Disjoint q.support s := (q.toMeasure_apply_eq_zero_iff hs).mp hqs
    exact (p.toMeasure_apply_eq_zero_iff hs).mpr (hdisj_q.mono_left hsub)

/-- The KL divergence of a `PMF` with itself is zero. -/
@[simp]
theorem pmfKL_self {V : Type*} (p : PMF V) : pmfKL p p = 0 := by
  let _ : MeasurableSpace V := ⊤
  exact InformationTheory.klDiv_self p.toMeasure

/-- The KL divergence between two `PMF`s vanishes if and only if they are equal. -/
theorem pmfKL_eq_zero_iff {V : Type*} (p q : PMF V) : pmfKL p q = 0 ↔ p = q := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  rw [pmfKL_def, InformationTheory.klDiv_eq_zero_iff]
  constructor
  · intro h
    ext v
    have hv := congrArg (fun μ : MeasureTheory.Measure V ↦ μ {v}) h
    simpa [PMF.toMeasure_apply_singleton] using hv
  · intro h
    rw [h]

/-- If the support of `p` is not contained in the support of `q`, then `pmfKL p q = ⊤`. -/
theorem pmfKL_eq_top_of_not_support_subset {V : Type*} {p q : PMF V}
    (h : ¬ p.support ⊆ q.support) : pmfKL p q = ⊤ := by
  let _ : MeasurableSpace V := ⊤
  rw [pmfKL_def]
  exact InformationTheory.klDiv_of_not_ac ((pmf_toMeasure_ac_iff p q).not.mpr h)

/-- Under support inclusion on a finite type, `pmfKLReal` is nonnegative. -/
theorem pmfKLReal_nonneg {V : Type*} [Fintype V] {p q : PMF V} (h : p.support ⊆ q.support) :
    0 ≤ pmfKLReal p q := by
  rw [pmfKLReal_def]
  refine InformationTheory.discreteKLDiv_nonneg
    (pmf_toReal_nonneg p) (pmf_toReal_nonneg q) p.sum_toReal_eq_one q.sum_toReal_eq_one ?_
  intro v hqv
  rw [pmf_toReal_eq_zero_iff] at hqv ⊢
  by_contra hpv
  exact (q.mem_support_iff v).mp (h ((p.mem_support_iff v).mpr hpv)) hqv

/-- Under support inclusion on a finite type, `pmfKL` equals `ENNReal.ofReal (pmfKLReal p q)`. -/
theorem pmfKL_eq_ofReal_pmfKLReal {V : Type*} [Fintype V] {p q : PMF V}
    (h : p.support ⊆ q.support) : pmfKL p q = ENNReal.ofReal (pmfKLReal p q) := by
  have hcross := InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top p q
  rw [← pmfKL_def] at hcross
  have hsum :
      InformationTheory.pmfShannonEntropyReal p + pmfKLReal p q =
        ∑ v : V, -(p v).toReal * Real.log (q v).toReal := by
    rw [InformationTheory.pmfShannonEntropyReal_def, pmfKLReal_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hp : p v = 0
    · have hp0 : (p v).toReal = 0 := (pmf_toReal_eq_zero_iff p v).mpr hp
      simp [Real.negMulLog, hp0]
    · have hp_pos : 0 < (p v).toReal := (pmf_toReal_pos_iff p v).mpr hp
      have hq_pos : 0 < (q v).toReal :=
        (pmf_mem_support_iff_toReal_pos q v).mp (h ((p.mem_support_iff v).mpr hp))
      rw [Real.negMulLog, Real.log_div hp_pos.ne' hq_pos.ne']
      ring
  have h_eq :
      InformationTheory.pmfShannonEntropy p + ENNReal.ofReal (pmfKLReal p q) =
        InformationTheory.pmfShannonEntropy p + pmfKL p q := by
    rw [← hcross, InformationTheory.pmfCrossEntropy_fintype h,
      InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
      ← ENNReal.ofReal_add (InformationTheory.pmfShannonEntropyReal_nonneg p)
        (pmfKLReal_nonneg h), hsum]
  have hH_ne_top : InformationTheory.pmfShannonEntropy p ≠ ⊤ := by
    rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
    exact ENNReal.ofReal_ne_top
  exact ((ENNReal.add_right_inj hH_ne_top).mp h_eq).symm

/-- On a finite type, `pmfKL p q` is finite if and only if `p.support ⊆ q.support`. -/
theorem pmfKL_ne_top_iff {V : Type*} [Finite V] (p q : PMF V) :
    pmfKL p q ≠ ⊤ ↔ p.support ⊆ q.support := by
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hne
    by_contra hsub
    exact hne (pmfKL_eq_top_of_not_support_subset hsub)
  · intro hsub
    rw [pmfKL_eq_ofReal_pmfKLReal hsub]
    exact ENNReal.ofReal_ne_top

/-- On a finite type, `pmfKL p q = ⊤` if and only if `¬ p.support ⊆ q.support`. -/
theorem pmfKL_eq_top_iff {V : Type*} [Finite V] (p q : PMF V) :
    pmfKL p q = ⊤ ↔ ¬ p.support ⊆ q.support := by
  simpa using (pmfKL_ne_top_iff p q).not

/-- Under support inclusion on a finite type, `(pmfKL p q).toReal` equals `pmfKLReal p q`. -/
theorem pmfKL_toReal_eq_pmfKLReal {V : Type*} [Fintype V] {p q : PMF V}
    (h : p.support ⊆ q.support) : (pmfKL p q).toReal = pmfKLReal p q := by
  rw [pmfKL_eq_ofReal_pmfKLReal h, ENNReal.toReal_ofReal (pmfKLReal_nonneg h)]

/-- Under support inclusion on a finite type, `pmfKLReal p q = 0` if and only if `p = q`. -/
theorem pmfKLReal_eq_zero_iff {V : Type*} [Fintype V] {p q : PMF V}
    (h : p.support ⊆ q.support) : pmfKLReal p q = 0 ↔ p = q := by
  rw [← pmfKL_eq_zero_iff, pmfKL_eq_ofReal_pmfKLReal h, ENNReal.ofReal_eq_zero]
  exact ⟨fun heq ↦ heq.le, fun hle ↦ le_antisymm hle (pmfKLReal_nonneg h)⟩

/-- The real-valued KL divergence of a `PMF` with itself is zero. -/
@[simp]
theorem pmfKLReal_self {V : Type*} [Fintype V] (p : PMF V) : pmfKLReal p p = 0 := by
  rw [pmfKLReal_def, InformationTheory.discreteKLDiv_self]

end Papers.arxiv_2609_15987
