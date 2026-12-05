module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang, "Exact Online Rank Recycling
   in Floyd's Uniform Subset Sampler", arXiv:2607.14302, https://arxiv.org/abs/2607.14302.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang,
"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler",
arXiv:2607.14302 (v1), https://arxiv.org/abs/2607.14302.
Original paper copyright (c) 2026 Yingqi Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2607.14302/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform Random States, Digit Bijections, Bounded Draws, and Branch-State Loss

This module formalizes Section 1 (`\ref{sec:introduction}`) and Section 2
(`\ref{sec:uniform-states}`, `\ref{subsec:bounded}`, `\ref{subsec:branch-loss}`) of
Yingqi Zhang, *"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler"*
(`arXiv:2607.14302v1`), providing the core definitions, digit bijections, history-mixing lemma,
and branch-loss bounds used by `BoundedDraw.lean` and `OnlineSampling.lean`.

## Main declarations

* `Papers.arxiv_2607_14302.subsetEntropy`: Shannon entropy
  $H_{n,m} = \log_2 \binom{n}{m}$ of a uniformly random $m$-subset of $[n]$ (Equation 1).
* `Papers.arxiv_2607_14302.descFactorial_eq_div_factorial`,
  `Papers.arxiv_2607_14302.descFactorial_eq_choose_mul_factorial`: falling-factorial
  factorization $P(n,k) = \frac{n!}{(n-k)!} = \binom{n}{k} k!$ (Equation 3).
* `Papers.arxiv_2607_14302.IsUniformState`,
  `Papers.arxiv_2607_14302.IsUniformStateIndep`,
  `Papers.arxiv_2607_14302.isUniformState_const_iff_map_eq_uniformOn`,
  `Papers.arxiv_2607_14302.IsUniformState.map_eq_uniformOn`: Definition 1 of a uniform random
  state $(Z, M)$ satisfying $Z \mid M \sim \mathrm{Unif}([M])$, its external independence
  contract $(Z, M) \perp Y$, and its equivalence with `ProbabilityTheory.uniformOn`.
* `Papers.arxiv_2607_14302.indepFun_of_measurable_of_preimage_singleton`: countable-discrete
  singleton-preimage independence criterion.
* `Papers.arxiv_2607_14302.appendDigitEquiv`,
  `Papers.arxiv_2607_14302.IsUniformStateIndep.appendDigit`:
  source-digit append bijection $[M] \times [A] \simeq [AM]$ (Equation 4) and its probabilistic
  invariance theorem.
* `Papers.arxiv_2607_14302.mergeDigitEquiv`,
  `Papers.arxiv_2607_14302.IsUniformState.recycleDigit_indep`:
  recycled-digit merge bijection $[M] \times [r] \simeq [Mr]$ (Equation 5) and its probabilistic
  invariance theorem.
* `Papers.arxiv_2607_14302.acceptedSplitEquiv`,
  `Papers.arxiv_2607_14302.rejectedSplitEquiv`: accepted-branch split bijection
  $[qN] \simeq [N] \times [q]$ (Equation 6) and rejected-branch offset bijection
  $\{qN, \ldots, M-1\} \simeq [s]$.
* `Papers.arxiv_2607_14302.exists_pow_mul_mod_mul_lt`,
  `Papers.arxiv_2607_14302.boundedDraw_contract_of_conditional`,
  `Papers.arxiv_2607_14302.acceptedSplit_uniform_and_indep`: arithmetic termination bound,
  history-mixing lemma, and accepted-branch split lemma used to prove Proposition 2
  (`\label{prop:draw-contract}`) in `BoundedDraw.lean`.
* `Papers.arxiv_2607_14302.splitRejRate`,
  `Papers.arxiv_2607_14302.accBranchLoss`,
  `Papers.arxiv_2607_14302.rejBranchLoss`,
  `Papers.arxiv_2607_14302.binaryEntropy`,
  `Papers.arxiv_2607_14302.expectedSplitLoss_eq_binaryEntropy`,
  `Papers.arxiv_2607_14302.expectedSplitLoss_eq_binaryEntropy_of_zero`,
  `Papers.arxiv_2607_14302.accBranchLoss_nonneg`,
  `Papers.arxiv_2607_14302.rejBranchLoss_nonneg`,
  `Papers.arxiv_2607_14302.totalBranchLoss_le`: branch-state entropy loss identities
  (Equations 7–10) and the geometric-domination series bound used to bound the expected total
  branch loss of Algorithm 1 (Equation 11) in `BranchLoss.lean`.

## Source correspondence

* Section 1, Equations (1)–(3) (`\label{eq:subset-entropy}`, `\label{eq:falling-factorization}`).
* Section 2, Definition 1, Equations (4)–(5) (`\label{eq:append}`, `\label{eq:merge-digit}`).
* Section 2.1, Equation (6) (`\label{eq:accepted-split}`), and supporting lemmas for Algorithm 1
  (`\label{alg:range}`) and Proposition 2 (`\label{prop:draw-contract}`, completed in
  `BoundedDraw.lean`).
* Section 2.2, Equations (7)–(10) (`\label{eq:binary-entropy-loss}`) and the geometric-domination
  bound supporting Equation (11) (`\label{eq:range-loss-bound}`, completed in `BranchLoss.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2607_14302

/-! ### Section 1: Introduction — Subset entropy and falling-factorial factorization -/

/-- Shannon entropy $H_{n,m} = \log_2 \binom{n}{m}$ (in bits) of a uniformly random $m$-subset
of $[n] = \{0, \ldots, n-1\}$ (Section 1, Equation 1, `\label{eq:subset-entropy}`). -/
noncomputable def subsetEntropy (n m : ℕ) : ℝ :=
  Real.logb 2 (Nat.choose n m)

/-- Definitional equation for `subsetEntropy`. -/
theorem subsetEntropy_def (n m : ℕ) :
    subsetEntropy n m = Real.logb 2 (Nat.choose n m) := by rfl

/-- Selecting $0$ elements from $[n]$ has $0$ bits of entropy. -/
@[simp, grind =]
theorem subsetEntropy_zero_right (n : ℕ) : subsetEntropy n 0 = 0 := by
  simp [subsetEntropy]

/-- Selecting all $n$ elements from $[n]$ has $0$ bits of entropy. -/
@[simp, grind =]
theorem subsetEntropy_self (n : ℕ) : subsetEntropy n n = 0 := by
  simp [subsetEntropy]

/-- Symmetry of subset entropy under complementation: $H_{n, n-m} = H_{n, m}$ for $m \le n$. -/
theorem subsetEntropy_symm {n m : ℕ} (h : m ≤ n) :
    subsetEntropy n (n - m) = subsetEntropy n m := by
  simp [subsetEntropy, Nat.choose_symm h]

/-- The subset entropy $H_{n,m} = \log_2 \binom{n}{m}$ is nonnegative for $m \le n$. -/
theorem subsetEntropy_nonneg {n m : ℕ} (h : m ≤ n) :
    0 ≤ subsetEntropy n m := by
  rw [subsetEntropy_def]
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast Nat.choose_pos h

/-- Symmetry instance $H_{30000, 20000} = H_{30000, 10000}$ (Section 1, Equation 2). -/
theorem subsetEntropy_30000_20000_eq :
    subsetEntropy 30000 20000 = subsetEntropy 30000 10000 := by
  have h := subsetEntropy_symm (n := 30000) (m := 10000) (by omega)
  norm_num at h
  exact h

/-- First equality of Equation 3 (`\label{eq:falling-factorization}`): the number of ordered
$k$-samples from $[n]$ is $P(n,k) = \frac{n!}{(n-k)!}$ for $k \le n$. -/
theorem descFactorial_eq_div_factorial {n k : ℕ} (h : k ≤ n) :
    Nat.descFactorial n k = n.factorial / (n - k).factorial :=
  Nat.descFactorial_eq_div h

/-- Second equality of Equation 3 (`\label{eq:falling-factorization}`): the number of ordered
$k$-samples from $[n]$ factors into an unordered subset choice and an internal permutation,
$P(n,k) = \binom{n}{k} k!$. -/
theorem descFactorial_eq_choose_mul_factorial (n k : ℕ) :
    Nat.descFactorial n k = n.choose k * k.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-! ### Section 2: Uniform random states and digit bijections -/

/-- Definition 1 (Uniform state): A pair of $\mathbb{N}$-valued random variables $(Z, M)$ is a
uniform state if almost surely $0 < M$ and $Z < M$, and conditional on $M = m$ ($m > 0$), $Z$ is
uniformly distributed on $[m] = \{0, \ldots, m-1\}$, i.e.,
$\mu\{Z = z, M = m\} = \mu\{M = m\} / m$ for every $z < m$. -/
structure IsUniformState {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z M : Ω → ℕ) : Prop where
  /-- Almost surely the modulus $M$ is positive and the state $Z$ lies in $[M]$. -/
  ae_lt : ∀ᵐ ω ∂μ, 0 < M ω ∧ Z ω < M ω
  /-- Conditional on $M = m$ ($m > 0$), each state value $z < m$ has measure $\mu\{M = m\} / m$. -/
  measure_eq_of_lt : ∀ m : ℕ, 0 < m → ∀ z < m,
    μ {ω | Z ω = z ∧ M ω = m} = μ {ω | M ω = m} / (m : ENNReal)

/-- Definition 1 (Uniform state independent of an external variable): $(Z, M)$ is a uniform state
independent of $Y$ if $(Z, M)$ is a uniform state and the pair $(Z, M)$ is independent of $Y$. -/
def IsUniformStateIndep {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Z M : Ω → ℕ) (Y : Ω → α) : Prop :=
  IsUniformState μ Z M ∧ IndepFun (fun ω ↦ (Z ω, M ω)) Y μ

/-- Definitional equation for `IsUniformStateIndep`. -/
theorem isUniformStateIndep_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Z M : Ω → ℕ) (Y : Ω → α) :
    IsUniformStateIndep μ Z M Y =
      (IsUniformState μ Z M ∧ IndepFun (fun ω ↦ (Z ω, M ω)) Y μ) := by rfl

/-- Characterization of `IsUniformStateIndep` as the conjunction of `IsUniformState` and
`IndepFun`. -/
@[simp, grind =]
theorem isUniformStateIndep_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (Z M : Ω → ℕ) (Y : Ω → α) :
    IsUniformStateIndep μ Z M Y ↔
      IsUniformState μ Z M ∧ IndepFun (fun ω ↦ (Z ω, M ω)) Y μ := by rfl

/-- For a uniform state $(Z, M)$, any out-of-range event $\{Z = z, M = m\}$ with $m \le z$ has
measure zero. -/
theorem IsUniformState.measure_eq_zero_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z M : Ω → ℕ} (h : IsUniformState μ Z M) {z m : ℕ} (hzm : m ≤ z) :
    μ {ω | Z ω = z ∧ M ω = m} = 0 := by
  apply measure_mono_null (t := {ω | ¬(0 < M ω ∧ Z ω < M ω)})
  · intro ω ⟨hz, hm⟩
    change ¬(0 < M ω ∧ Z ω < M ω)
    omega
  · exact ae_iff.mp h.ae_lt

/-- For a uniform state $(Z, M)$, the zero-modulus event $\{M = 0\}$ has measure zero. -/
theorem IsUniformState.measure_modulus_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z M : Ω → ℕ} (h : IsUniformState μ Z M) :
    μ {ω | M ω = 0} = 0 := by
  apply measure_mono_null (t := {ω | ¬(0 < M ω ∧ Z ω < M ω)})
  · intro ω hm
    change M ω = 0 at hm
    change ¬(0 < M ω ∧ Z ω < M ω)
    omega
  · exact ae_iff.mp h.ae_lt

/-- For a deterministic positive modulus $M \equiv m_0 > 0$ on a probability space, $(Z, m_0)$ is a
uniform state if and only if $Z < m_0$ almost surely and $\mu\{Z = z\} = 1 / m_0$ for all
$z < m_0$ (Definition 1). -/
theorem isUniformState_const_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℕ) {m₀ : ℕ} (hm₀ : 0 < m₀) :
    IsUniformState μ Z (fun _ ↦ m₀) ↔
      (∀ᵐ ω ∂μ, Z ω < m₀) ∧ ∀ z < m₀, μ {ω | Z ω = z} = 1 / (m₀ : ENNReal) := by
  constructor
  · intro h
    refine ⟨h.ae_lt.mono fun ω hω ↦ hω.2, fun z hz ↦ ?_⟩
    have h1 := h.measure_eq_of_lt m₀ hm₀ z hz
    simp only [and_true, ofPred_true, measure_univ] at h1
    exact h1
  · rintro ⟨hae, hmeas⟩
    refine ⟨hae.mono fun ω hω ↦ ⟨hm₀, hω⟩, fun m hm z hz ↦ ?_⟩
    by_cases hmm₀ : m = m₀
    · subst hmm₀
      simp only [and_true, ofPred_true, measure_univ]
      exact hmeas z hz
    · have h_empty1 : {ω : Ω | Z ω = z ∧ m₀ = m} = ∅ := by
        ext ω
        simp [Ne.symm hmm₀]
      have h_empty2 : {ω : Ω | m₀ = m} = ∅ := by
        ext ω
        simp [Ne.symm hmm₀]
      simp [h_empty1, h_empty2]

/-- Bridge to Mathlib's canonical `ProbabilityTheory.uniformOn`: for a measurable random variable
$Z : \Omega \to \mathbb{N}$ and a deterministic positive modulus $m_0 > 0$, $(Z, m_0)$ is a
uniform state if and only if the pushforward law $\mu.\mathrm{map}\, Z$ equals
$\mathrm{uniformOn}([m_0])$. -/
theorem isUniformState_const_iff_map_eq_uniformOn {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℕ} (hZ : Measurable Z)
    {m₀ : ℕ} (hm₀ : 0 < m₀) :
    IsUniformState μ Z (fun _ ↦ m₀) ↔
      μ.map Z = ProbabilityTheory.uniformOn (Finset.range m₀ : Set ℕ) := by
  rw [isUniformState_const_iff μ Z hm₀]
  have hunif_single : ∀ z : ℕ,
      ProbabilityTheory.uniformOn (Finset.range m₀ : Set ℕ) {z} =
        if z < m₀ then 1 / (m₀ : ENNReal) else 0 := by
    intro z
    have hset : ({z} : Set ℕ) = (↑({z} : Finset ℕ) : Set ℕ) := by simp
    rw [hset, ProbabilityTheory.uniformOn_apply_finset, Finset.card_range]
    by_cases hz : z < m₀ <;> simp [hz]
  constructor
  · rintro ⟨hae, hprob⟩
    ext s _
    have hs_union : s = ⋃ z : s, {(z : ℕ)} := by ext a; simp
    have hdisj : Pairwise (fun z₁ z₂ : s ↦ Disjoint ({(z₁ : ℕ)} : Set ℕ) {(z₂ : ℕ)}) := by
      intro z₁ z₂ hne
      rw [Set.disjoint_singleton]
      exact fun h ↦ hne (Subtype.ext h)
    rw [hs_union, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _),
      measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _)]
    congr 1; ext ⟨z, _⟩
    rw [Measure.map_apply hZ (measurableSet_singleton z), hunif_single z]
    split_ifs with hz
    · exact hprob z hz
    · exact measure_mono_null (fun ω (hω : Z ω = z) ↦ show ¬ Z ω < m₀ by omega) (ae_iff.mp hae)
  · intro hmap
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [ae_iff]
      have hcompl : {ω : Ω | ¬ Z ω < m₀} = Z ⁻¹' (Finset.range m₀ : Set ℕ)ᶜ := by ext ω; simp
      rw [hcompl, ← Measure.map_apply hZ (Finset.measurableSet _).compl, hmap,
        ProbabilityTheory.uniformOn_eq_zero_iff (Finset.finite_toSet _)]
      exact Set.inter_compl_self _
    · have hsingle := congrArg (fun ν : Measure ℕ ↦ ν {z}) hmap
      rw [Measure.map_apply hZ (measurableSet_singleton z), hunif_single z] at hsingle
      simp only [hz, ↓reduceIte] at hsingle
      exact hsingle

/-- Forward direction of `isUniformState_const_iff_map_eq_uniformOn`: a deterministic-modulus
uniform state $(Z, m_0)$ has pushforward law `ProbabilityTheory.uniformOn (Finset.range m₀)`. -/
theorem IsUniformState.map_eq_uniformOn {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℕ} {m₀ : ℕ}
    (h : IsUniformState μ Z (fun _ ↦ m₀)) (hZ : Measurable Z) (hm₀ : 0 < m₀) :
    μ.map Z = ProbabilityTheory.uniformOn (Finset.range m₀ : Set ℕ) :=
  (isUniformState_const_iff_map_eq_uniformOn μ hZ hm₀).mp h

/-- Joint event factorization for a uniform state $(Z, M)$ independent of $Y$: for any $m > 0$,
$z < m$, and measurable event $E$,
$\mu(\{Z = z, M = m\} \cap Y^{-1}(E)) = (\mu\{M = m\} / m) \cdot \mu(Y^{-1}(E))$. -/
theorem IsUniformStateIndep.measure_inter_preimage {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} {Z M : Ω → ℕ} {Y : Ω → α}
    (h : IsUniformStateIndep μ Z M Y) {m z : ℕ} (hm : 0 < m) (hz : z < m)
    {E : Set α} (hE : MeasurableSet E) :
    μ ({ω | Z ω = z ∧ M ω = m} ∩ Y ⁻¹' E) =
      (μ {ω | M ω = m} / (m : ENNReal)) * μ (Y ⁻¹' E) := by
  have hpre : {ω | Z ω = z ∧ M ω = m} = (fun ω ↦ (Z ω, M ω)) ⁻¹' {(z, m)} := by
    ext ω
    simp [Prod.ext_iff]
  rw [hpre, h.2.measure_inter_preimage_eq_mul {(z, m)} E (measurableSet_singleton _) hE,
    ← hpre, h.1.measure_eq_of_lt m hm z hz]

/-- Helper identity in `ENNReal`: $(a / b) \cdot (1 / c) = a / (c \cdot b)$ for natural numbers
$b, c$. -/
private theorem ennreal_div_nat_mul_one_div_nat (a : ENNReal) (b c : ℕ) :
    (a / (b : ENNReal)) * (1 / (c : ENNReal)) = a / ((c * b : ℕ) : ENNReal) := by
  rw [div_eq_mul_inv, one_div, div_eq_mul_inv, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top b)) (Or.inl (ENNReal.natCast_ne_top c)),
    mul_assoc, mul_comm (b : ENNReal)⁻¹]

/-- Helper criterion: a measurable function $X : \Omega \to \beta$ into a countable discrete
measurable space is independent of $Y : \Omega \to \alpha$ whenever singleton preimages factorize
against all measurable preimages of $Y$. -/
theorem indepFun_of_measurable_of_preimage_singleton
    {Ω β α : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [MeasurableSpace α]
    {μ : Measure Ω} {X : Ω → β} {Y : Ω → α}
    (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ (b : β) (E : Set α), MeasurableSet E →
      μ (X ⁻¹' {b} ∩ Y ⁻¹' E) = μ (X ⁻¹' {b}) * μ (Y ⁻¹' E)) :
    IndepFun X Y μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s E _ hE
  have hs_union : X ⁻¹' s = ⋃ b : s, X ⁻¹' {(b : β)} := by
    ext ω
    simp
  have hsE_union : X ⁻¹' s ∩ Y ⁻¹' E = ⋃ b : s, (X ⁻¹' {(b : β)} ∩ Y ⁻¹' E) := by
    ext ω
    simp
  have hdisj1 : Pairwise (fun b₁ b₂ : s ↦ Disjoint (X ⁻¹' {(b₁ : β)}) (X ⁻¹' {(b₂ : β)})) := by
    intro b₁ b₂ hb
    rw [Set.disjoint_iff]
    intro ω ⟨h₁, h₂⟩
    apply hb
    ext
    simpa [mem_preimage, mem_singleton_iff] using h₁.symm.trans h₂
  have hdisj2 : Pairwise (fun b₁ b₂ : s ↦
      Disjoint (X ⁻¹' {(b₁ : β)} ∩ Y ⁻¹' E) (X ⁻¹' {(b₂ : β)} ∩ Y ⁻¹' E)) := by
    intro b₁ b₂ hb
    exact (hdisj1 hb).mono inter_subset_left inter_subset_left
  rw [hsE_union, measure_iUnion hdisj2 (fun b ↦ (hX (measurableSet_singleton _)).inter (hY hE)),
    hs_union, measure_iUnion hdisj1 (fun b ↦ hX (measurableSet_singleton _))]
  simp_rw [h _ E hE, ENNReal.tsum_mul_right]

/-! #### Appending a source digit (Equation 4) -/

/-- Arithmetic operation of appending a source digit $u \in [A]$ to a state $z \in [M]$
(Section 2, Equation 4, `\label{eq:append}`). -/
def appendDigit (A z u : ℕ) : ℕ :=
  A * z + u

/-- Definitional equation for `appendDigit`. -/
theorem appendDigit_def (A z u : ℕ) : appendDigit A z u = A * z + u := by rfl

/-- Evaluation simp lemma for `appendDigit`. -/
@[simp, grind =]
theorem appendDigit_apply (A z u : ℕ) : appendDigit A z u = A * z + u := by rfl

/-- The source-digit append bijection $[M] \times [A] \simeq [AM]$ sending $(z, u) \mapsto Az + u$
with inverse $w \mapsto (\lfloor w / A \rfloor, w \bmod A)$
(Section 2, Equation 4, `\label{eq:append}`). -/
def appendDigitEquiv (M A : ℕ) : Fin M × Fin A ≃ Fin (A * M) where
  toFun p :=
    ⟨A * p.1.val + p.2.val, by
      calc A * p.1.val + p.2.val
        _ < A * p.1.val + A := Nat.add_lt_add_left p.2.isLt _
        _ = A * (p.1.val + 1) := by ring
        _ ≤ A * M := Nat.mul_le_mul_left A p.1.isLt⟩
  invFun w :=
    have hA : 0 < A := Nat.pos_of_mul_pos_right w.pos
    (⟨w.val / A, Nat.div_lt_of_lt_mul w.isLt⟩, ⟨w.val % A, Nat.mod_lt w.val hA⟩)
  left_inv := by
    rintro ⟨z, u⟩
    ext
    · dsimp
      rw [Nat.mul_add_div u.pos, Nat.div_eq_of_lt u.isLt, add_zero]
    · dsimp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  right_inv := by
    intro w
    ext
    dsimp
    exact Nat.div_add_mod w.val A

/-- Evaluation of `appendDigitEquiv` on a pair $(z, u) \in [M] \times [A]$. -/
@[simp, grind =]
theorem appendDigitEquiv_apply (M A : ℕ) (p : Fin M × Fin A) :
    (appendDigitEquiv M A p).val = A * p.1.val + p.2.val := by rfl

/-- First component of `(appendDigitEquiv M A).symm`. -/
@[simp, grind =]
theorem appendDigitEquiv_symm_apply_fst (M A : ℕ) (w : Fin (A * M)) :
    ((appendDigitEquiv M A).symm w).1.val = w.val / A := by rfl

/-- Second component of `(appendDigitEquiv M A).symm`. -/
@[simp, grind =]
theorem appendDigitEquiv_symm_apply_snd (M A : ℕ) (w : Fin (A * M)) :
    ((appendDigitEquiv M A).symm w).2.val = w.val % A := by rfl

/-- Appending an independent source digit $U \sim \mathrm{Unif}([A])$ to a uniform state
$(Z, M)$ independent of $Y$ produces a new uniform state $(AZ + U, AM)$ independent of $Y$
(Section 2, Equation 4 and Proposition 2 loop invariant). -/
theorem IsUniformStateIndep.appendDigit {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z M U : Ω → ℕ} {Y : Ω → α} {A : ℕ}
    (hZMY : IsUniformStateIndep μ Z M Y) (hA : 0 < A)
    (hU : IsUniformState μ U (fun _ ↦ A))
    (hIndep : IndepFun (fun ω ↦ ((Z ω, M ω), Y ω)) U μ)
    (hZ_meas : Measurable Z) (hM_meas : Measurable M)
    (hU_meas : Measurable U) (hY_meas : Measurable Y) :
    IsUniformStateIndep μ (fun ω ↦ A * Z ω + U ω) (fun ω ↦ A * M ω) Y := by
  obtain ⟨hU_ae, hU_prob⟩ := (isUniformState_const_iff μ U hA).mp hU
  have hae : ∀ᵐ ω ∂μ, 0 < A * M ω ∧ A * Z ω + U ω < A * M ω := by
    filter_upwards [hZMY.1.ae_lt, hU_ae] with ω ⟨hM_pos, hZM_lt⟩ hU_lt
    refine ⟨Nat.mul_pos hA hM_pos, ?_⟩
    calc A * Z ω + U ω
      _ < A * Z ω + A := Nat.add_lt_add_left hU_lt _
      _ = A * (Z ω + 1) := by ring
      _ ≤ A * M ω := Nat.mul_le_mul_left A hZM_lt
  have hjoint : ∀ (m₁ : ℕ), 0 < m₁ → ∀ w < m₁, ∀ (E : Set α), MeasurableSet E →
      μ ({ω | A * Z ω + U ω = w ∧ A * M ω = m₁} ∩ Y ⁻¹' E) =
        (μ {ω | A * M ω = m₁} / (m₁ : ENNReal)) * μ (Y ⁻¹' E) := by
    intro m₁ hm₁ w hw E hE
    by_cases hdvd : A ∣ m₁
    · obtain ⟨m, rfl⟩ := hdvd
      have hm : 0 < m := Nat.pos_of_mul_pos_left hm₁
      let z := w / A
      let u := w % A
      have hu : u < A := Nat.mod_lt w hA
      have hz : z < m := Nat.div_lt_of_lt_mul hw
      have h_ae_eq :
          ({ω | A * Z ω + U ω = w ∧ A * M ω = A * m} ∩ Y ⁻¹' E : Set Ω) =ᵐ[μ]
            (({ω | Z ω = z ∧ M ω = m} ∩ Y ⁻¹' E) ∩ {ω | U ω = u}) := by
        filter_upwards [hU_ae] with ω hU_lt
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
        constructor
        · rintro ⟨⟨hw_eq, hm_eq⟩, hYE⟩
          have hm' : M ω = m := Nat.eq_of_mul_eq_mul_left hA hm_eq
          have hz' : Z ω = z := by
            have : (A * Z ω + U ω) / A = w / A := by rw [hw_eq]
            rw [Nat.mul_add_div hA, Nat.div_eq_of_lt hU_lt, add_zero] at this
            exact this
          have hu' : U ω = u := by
            have : (A * Z ω + U ω) % A = w % A := by rw [hw_eq]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hU_lt] at this
            exact this
          exact ⟨⟨⟨hz', hm'⟩, hYE⟩, hu'⟩
        · rintro ⟨⟨⟨hz', hm'⟩, hYE⟩, hu'⟩
          rw [hz', hm', hu']
          exact ⟨⟨Nat.div_add_mod w A, rfl⟩, hYE⟩
      rw [measure_congr h_ae_eq]
      have hpre1 : ({ω | Z ω = z ∧ M ω = m} ∩ Y ⁻¹' E) =
          (fun ω ↦ ((Z ω, M ω), Y ω)) ⁻¹' ({(z, m)} ×ˢ E) := by
        ext ω
        simp [Prod.ext_iff]
      have hpre2 : {ω | U ω = u} = U ⁻¹' {u} := rfl
      rw [hpre1, hpre2,
        hIndep.measure_inter_preimage_eq_mul _ _
          ((measurableSet_singleton _).prod hE) (measurableSet_singleton _),
        ← hpre1, ← hpre2, hZMY.measure_inter_preimage hm hz hE, hU_prob u hu]
      have hM_eq : {ω | A * M ω = A * m} = {ω | M ω = m} := by
        ext ω
        simp [Nat.mul_right_inj hA.ne']
      rw [hM_eq, mul_right_comm, ennreal_div_nat_mul_one_div_nat]
    · have hempty : {ω | A * M ω = m₁} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        exact hdvd ⟨M ω, h.symm⟩
      have hempty2 : ({ω | A * Z ω + U ω = w ∧ A * M ω = m₁} ∩ Y ⁻¹' E) = ∅ := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h _
        exact False.elim (hdvd ⟨M ω, h.2.symm⟩)
      simp [hempty, hempty2]
  have hunif : IsUniformState μ (fun ω ↦ A * Z ω + U ω) (fun ω ↦ A * M ω) := by
    refine ⟨hae, fun m₁ hm₁ w hw ↦ ?_⟩
    simpa using hjoint m₁ hm₁ w hw univ MeasurableSet.univ
  refine ⟨hunif, ?_⟩
  have hZM_meas : Measurable (fun ω ↦ (A * Z ω + U ω, A * M ω)) := by fun_prop
  apply indepFun_of_measurable_of_preimage_singleton hZM_meas hY_meas
  rintro ⟨w, m₁⟩ E hE
  have hpre : (fun ω ↦ (A * Z ω + U ω, A * M ω)) ⁻¹' {(w, m₁)} =
      {ω | A * Z ω + U ω = w ∧ A * M ω = m₁} := by
    ext ω
    simp [Prod.ext_iff]
  rw [hpre]
  by_cases hm₁ : 0 < m₁
  · by_cases hw : w < m₁
    · rw [hjoint m₁ hm₁ w hw E hE, hunif.measure_eq_of_lt m₁ hm₁ w hw]
    · have hzero := hunif.measure_eq_zero_of_le (not_lt.mp hw)
      have hzero_inter : μ ({ω | A * Z ω + U ω = w ∧ A * M ω = m₁} ∩ Y ⁻¹' E) = 0 :=
        measure_mono_null inter_subset_left hzero
      rw [hzero, hzero_inter, zero_mul]
  · have hm₁_zero : m₁ = 0 := Nat.eq_zero_of_not_pos hm₁
    subst hm₁_zero
    have hzero := hunif.measure_eq_zero_of_le (Nat.zero_le w)
    have hzero_inter : μ ({ω | A * Z ω + U ω = w ∧ A * M ω = 0} ∩ Y ⁻¹' E) = 0 :=
      measure_mono_null inter_subset_left hzero
    rw [hzero, hzero_inter, zero_mul]

/-! #### Merging a recycled digit (Equation 5) -/

/-- Arithmetic operation of merging a recycled digit $d \in [r]$ into a state $z \in [M]$
(Section 2, Equation 5, `\label{eq:merge-digit}`). -/
def recycleDigit (r z d : ℕ) : ℕ :=
  r * z + d

/-- Definitional equation for `recycleDigit`. -/
theorem recycleDigit_def (r z d : ℕ) : recycleDigit r z d = r * z + d := by rfl

/-- Evaluation simp lemma for `recycleDigit`. -/
@[simp, grind =]
theorem recycleDigit_apply (r z d : ℕ) : recycleDigit r z d = r * z + d := by rfl

/-- State update $\mathrm{Recycle}(d, r)$ mapping a uniform state $(z, m)$ and a recycled
digit $d \in [r]$ to $(rz + d, rm)$ (Section 2, Equation 5, `\label{eq:merge-digit}`). -/
def recycleState (r : ℕ) (state : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  (r * state.1 + d, r * state.2)

/-- Definitional equation for `recycleState`. -/
theorem recycleState_def (r : ℕ) (state : ℕ × ℕ) (d : ℕ) :
    recycleState r state d = (r * state.1 + d, r * state.2) := by rfl

/-- First component of `recycleState`. -/
@[simp, grind =]
theorem recycleState_fst (r : ℕ) (state : ℕ × ℕ) (d : ℕ) :
    (recycleState r state d).1 = r * state.1 + d := by rfl

/-- Second component of `recycleState`. -/
@[simp, grind =]
theorem recycleState_snd (r : ℕ) (state : ℕ × ℕ) (d : ℕ) :
    (recycleState r state d).2 = r * state.2 := by rfl

/-- The recycled-digit merge bijection $[M] \times [r] \simeq [Mr]$ sending $(z, d) \mapsto rz + d$
with inverse $w \mapsto (\lfloor w / r \rfloor, w \bmod r)$
(Section 2, Equation 5, `\label{eq:merge-digit}`). -/
def mergeDigitEquiv (M r : ℕ) : Fin M × Fin r ≃ Fin (M * r) where
  toFun p :=
    ⟨r * p.1.val + p.2.val, by
      calc r * p.1.val + p.2.val
        _ < r * p.1.val + r := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * r := by ring
        _ ≤ M * r := Nat.mul_le_mul_right r p.1.isLt⟩
  invFun w :=
    have hr : 0 < r := Nat.pos_of_mul_pos_left w.pos
    (⟨w.val / r, (Nat.div_lt_iff_lt_mul hr).mpr w.isLt⟩, ⟨w.val % r, Nat.mod_lt w.val hr⟩)
  left_inv := by
    rintro ⟨z, d⟩
    ext
    · dsimp
      rw [Nat.mul_add_div d.pos, Nat.div_eq_of_lt d.isLt, add_zero]
    · dsimp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
  right_inv := by
    intro w
    ext
    dsimp
    exact Nat.div_add_mod w.val r

/-- Evaluation of `mergeDigitEquiv` on a pair $(z, d) \in [M] \times [r]$. -/
@[simp, grind =]
theorem mergeDigitEquiv_apply (M r : ℕ) (p : Fin M × Fin r) :
    (mergeDigitEquiv M r p).val = r * p.1.val + p.2.val := by rfl

/-- First component of `(mergeDigitEquiv M r).symm`. -/
@[simp, grind =]
theorem mergeDigitEquiv_symm_apply_fst (M r : ℕ) (w : Fin (M * r)) :
    ((mergeDigitEquiv M r).symm w).1.val = w.val / r := by rfl

/-- Second component of `(mergeDigitEquiv M r).symm`. -/
@[simp, grind =]
theorem mergeDigitEquiv_symm_apply_snd (M r : ℕ) (w : Fin (M * r)) :
    ((mergeDigitEquiv M r).symm w).2.val = w.val % r := by rfl

/-- Merging a recycled digit $D \sim \mathrm{Unif}([r])$ into a uniform state $(Z, M)$
produces a uniform state $(rZ + D, rM)$ independent of $Y$ whenever $D$ is independent of $Y$
and $(Z, M)$ is independent of $(D, Y)$ (Section 2, Equation 5, `\label{eq:merge-digit}`). -/
theorem IsUniformState.recycleDigit_indep {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z M D : Ω → ℕ} {Y : Ω → α} {r : ℕ}
    (hZM : IsUniformState μ Z M) (hr : 0 < r)
    (hD : IsUniformState μ D (fun _ ↦ r))
    (hDY : IndepFun D Y μ)
    (hZM_DY : IndepFun (fun ω ↦ (Z ω, M ω)) (fun ω ↦ (D ω, Y ω)) μ)
    (hZ_meas : Measurable Z) (hM_meas : Measurable M)
    (hD_meas : Measurable D) (hY_meas : Measurable Y) :
    IsUniformStateIndep μ (fun ω ↦ r * Z ω + D ω) (fun ω ↦ r * M ω) Y := by
  obtain ⟨hD_ae, hD_prob⟩ := (isUniformState_const_iff μ D hr).mp hD
  have hae : ∀ᵐ ω ∂μ, 0 < r * M ω ∧ r * Z ω + D ω < r * M ω := by
    filter_upwards [hZM.ae_lt, hD_ae] with ω ⟨hM_pos, hZM_lt⟩ hD_lt
    refine ⟨Nat.mul_pos hr hM_pos, ?_⟩
    calc r * Z ω + D ω
      _ < r * Z ω + r := Nat.add_lt_add_left hD_lt _
      _ = r * (Z ω + 1) := by ring
      _ ≤ r * M ω := Nat.mul_le_mul_left r hZM_lt
  have hjoint : ∀ (m₁ : ℕ), 0 < m₁ → ∀ w < m₁, ∀ (E : Set α), MeasurableSet E →
      μ ({ω | r * Z ω + D ω = w ∧ r * M ω = m₁} ∩ Y ⁻¹' E) =
        (μ {ω | r * M ω = m₁} / (m₁ : ENNReal)) * μ (Y ⁻¹' E) := by
    intro m₁ hm₁ w hw E hE
    by_cases hdvd : r ∣ m₁
    · obtain ⟨m, rfl⟩ := hdvd
      have hm : 0 < m := Nat.pos_of_mul_pos_left hm₁
      let z := w / r
      let d := w % r
      have hd : d < r := Nat.mod_lt w hr
      have hz : z < m := Nat.div_lt_of_lt_mul hw
      have h_ae_eq :
          ({ω | r * Z ω + D ω = w ∧ r * M ω = r * m} ∩ Y ⁻¹' E : Set Ω) =ᵐ[μ]
            ({ω | Z ω = z ∧ M ω = m} ∩ ({ω | D ω = d} ∩ Y ⁻¹' E)) := by
        filter_upwards [hD_ae] with ω hD_lt
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
        constructor
        · rintro ⟨⟨hw_eq, hm_eq⟩, hYE⟩
          have hm' : M ω = m := Nat.eq_of_mul_eq_mul_left hr hm_eq
          have hz' : Z ω = z := by
            have : (r * Z ω + D ω) / r = w / r := by rw [hw_eq]
            rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hD_lt, add_zero] at this
            exact this
          have hd' : D ω = d := by
            have : (r * Z ω + D ω) % r = w % r := by rw [hw_eq]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hD_lt] at this
            exact this
          exact ⟨⟨hz', hm'⟩, hd', hYE⟩
        · rintro ⟨⟨hz', hm'⟩, hd', hYE⟩
          rw [hz', hm', hd']
          exact ⟨⟨Nat.div_add_mod w r, rfl⟩, hYE⟩
      rw [measure_congr h_ae_eq]
      have hpre1 : {ω | Z ω = z ∧ M ω = m} = (fun ω ↦ (Z ω, M ω)) ⁻¹' {(z, m)} := by
        ext ω
        simp [Prod.ext_iff]
      have hpre2 : ({ω | D ω = d} ∩ Y ⁻¹' E) = (fun ω ↦ (D ω, Y ω)) ⁻¹' ({d} ×ˢ E) := by
        ext ω
        simp
      have hpreD : {ω | D ω = d} = D ⁻¹' {d} := rfl
      rw [hpre1, hpre2,
        hZM_DY.measure_inter_preimage_eq_mul _ _
          (measurableSet_singleton _) ((measurableSet_singleton _).prod hE),
        ← hpre1, ← hpre2, hpreD,
        hDY.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) hE,
        ← hpreD, hZM.measure_eq_of_lt m hm z hz, hD_prob d hd]
      have hM_eq : {ω | r * M ω = r * m} = {ω | M ω = m} := by
        ext ω
        simp [Nat.mul_right_inj hr.ne']
      rw [hM_eq, ← mul_assoc, ennreal_div_nat_mul_one_div_nat]
    · have hempty : {ω | r * M ω = m₁} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        exact hdvd ⟨M ω, h.symm⟩
      have hempty2 : ({ω | r * Z ω + D ω = w ∧ r * M ω = m₁} ∩ Y ⁻¹' E) = ∅ := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h _
        exact False.elim (hdvd ⟨M ω, h.2.symm⟩)
      simp [hempty, hempty2]
  have hunif : IsUniformState μ (fun ω ↦ r * Z ω + D ω) (fun ω ↦ r * M ω) := by
    refine ⟨hae, fun m₁ hm₁ w hw ↦ ?_⟩
    simpa using hjoint m₁ hm₁ w hw univ MeasurableSet.univ
  refine ⟨hunif, ?_⟩
  have hZM_meas : Measurable (fun ω ↦ (r * Z ω + D ω, r * M ω)) := by fun_prop
  apply indepFun_of_measurable_of_preimage_singleton hZM_meas hY_meas
  rintro ⟨w, m₁⟩ E hE
  have hpre : (fun ω ↦ (r * Z ω + D ω, r * M ω)) ⁻¹' {(w, m₁)} =
      {ω | r * Z ω + D ω = w ∧ r * M ω = m₁} := by
    ext ω
    simp [Prod.ext_iff]
  rw [hpre]
  by_cases hm₁ : 0 < m₁
  · by_cases hw : w < m₁
    · rw [hjoint m₁ hm₁ w hw E hE, hunif.measure_eq_of_lt m₁ hm₁ w hw]
    · have hzero := hunif.measure_eq_zero_of_le (not_lt.mp hw)
      have hzero_inter : μ ({ω | r * Z ω + D ω = w ∧ r * M ω = m₁} ∩ Y ⁻¹' E) = 0 :=
        measure_mono_null inter_subset_left hzero
      rw [hzero, hzero_inter, zero_mul]
  · have hm₁_zero : m₁ = 0 := Nat.eq_zero_of_not_pos hm₁
    subst hm₁_zero
    have hzero := hunif.measure_eq_zero_of_le (Nat.zero_le w)
    have hzero_inter : μ ({ω | r * Z ω + D ω = w ∧ r * M ω = 0} ∩ Y ⁻¹' E) = 0 :=
      measure_mono_null inter_subset_left hzero
    rw [hzero, hzero_inter, zero_mul]

/-! ### Section 2.1: A recycled bounded-uniform sampler (Algorithm 1 & Proposition 2) -/

/-- The accepted-branch split bijection $[qN] \simeq [N] \times [q]$ sending
$z \mapsto (z \bmod N, \lfloor z / N \rfloor)$ with inverse $(x, z') \mapsto z'N + x$
(Section 2.1, Equation 6, `\label{eq:accepted-split}`). -/
def acceptedSplitEquiv (q N : ℕ) : Fin (q * N) ≃ Fin N × Fin q where
  toFun z :=
    have hN : 0 < N := Nat.pos_of_mul_pos_left z.pos
    (⟨z.val % N, Nat.mod_lt z.val hN⟩, ⟨z.val / N, (Nat.div_lt_iff_lt_mul hN).mpr z.isLt⟩)
  invFun p :=
    ⟨p.2.val * N + p.1.val, by
      calc p.2.val * N + p.1.val
        _ < p.2.val * N + N := Nat.add_lt_add_left p.1.isLt _
        _ = (p.2.val + 1) * N := by ring
        _ ≤ q * N := Nat.mul_le_mul_right N p.2.isLt⟩
  left_inv := by
    intro z
    ext
    dsimp
    rw [mul_comm (z.val / N) N]
    exact Nat.div_add_mod z.val N
  right_inv := by
    rintro ⟨x, z'⟩
    ext
    · dsimp
      rw [mul_comm z'.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
    · dsimp
      rw [mul_comm z'.val N, Nat.mul_add_div x.pos, Nat.div_eq_of_lt x.isLt, add_zero]

/-- First component (drawn output $X = Z \bmod N$) of `acceptedSplitEquiv`. -/
@[simp, grind =]
theorem acceptedSplitEquiv_apply_fst (q N : ℕ) (z : Fin (q * N)) :
    (acceptedSplitEquiv q N z).1.val = z.val % N := by rfl

/-- Second component (residual state $Z' = \lfloor Z / N \rfloor$) of `acceptedSplitEquiv`. -/
@[simp, grind =]
theorem acceptedSplitEquiv_apply_snd (q N : ℕ) (z : Fin (q * N)) :
    (acceptedSplitEquiv q N z).2.val = z.val / N := by rfl

/-- Inverse of `acceptedSplitEquiv` on $(x, z') \in [N] \times [q]$. -/
@[simp, grind =]
theorem acceptedSplitEquiv_symm_apply (q N : ℕ) (p : Fin N × Fin q) :
    ((acceptedSplitEquiv q N).symm p).val = p.2.val * N + p.1.val := by rfl

/-- The rejected-branch offset bijection $\{qN, \ldots, M-1\} \simeq [s]$ sending
$z \mapsto M - 1 - z$ for $M = qN + s$ (Section 2.1, Algorithm 1 line 16). -/
def rejectedSplitEquiv (M q N s : ℕ) (hM : M = q * N + s) :
    {z : ℕ // q * N ≤ z ∧ z < M} ≃ Fin s where
  toFun z := ⟨M - 1 - z.val, by omega⟩
  invFun u := ⟨M - 1 - u.val, by omega⟩
  left_inv z := by
    ext
    dsimp
    omega
  right_inv u := by
    ext
    dsimp
    omega

/-- Evaluation of `rejectedSplitEquiv` on $z \in \{qN, \ldots, M-1\}$. -/
@[simp, grind =]
theorem rejectedSplitEquiv_apply (M q N s : ℕ) (hM : M = q * N + s)
    (z : {z : ℕ // q * N ≤ z ∧ z < M}) :
    (rejectedSplitEquiv M q N s hM z).val = M - 1 - z.val := by rfl

/-- Evaluation of `(rejectedSplitEquiv M q N s hM).symm` on $u \in [s]$. -/
@[simp, grind =]
theorem rejectedSplitEquiv_symm_apply (M q N s : ℕ) (hM : M = q * N + s) (u : Fin s) :
    ((rejectedSplitEquiv M q N s hM).symm u).val = M - 1 - u.val := by rfl

/-- Finiteness of the expansion loop in Algorithm 1: for any $N \ge 1$, $R \in \mathbb{N}$,
$A \ge 2$, and initial modulus $M \ge 1$, there exists a finite number $k$ of source digit appends
after which the while-condition $((A^k M) \bmod N) R < A^k M$ holds. -/
theorem exists_pow_mul_mod_mul_lt {N R A M : ℕ}
    (hN : 0 < N) (hA : 2 ≤ A) (hM : 0 < M) :
    ∃ k : ℕ, ((A ^ k * M) % N) * R < A ^ k * M := by
  refine ⟨N * R, ?_⟩
  have hmod : (A ^ (N * R) * M) % N < N := Nat.mod_lt _ hN
  have h1 : ((A ^ (N * R) * M) % N) * R ≤ N * R := Nat.mul_le_mul_right R (le_of_lt hmod)
  have h2 : N * R < A ^ (N * R) := Nat.lt_pow_self (by omega)
  have h3 : A ^ (N * R) ≤ A ^ (N * R) * M := Nat.le_mul_of_pos_right _ hM
  omega

/-- When the expansion loop of Algorithm 1 exits with $(M \bmod N) R < M$, the split rejection
probability $s / M = (M \bmod N) / M$ is strictly less than $1 / R$. -/
theorem rejRate_lt_inv_of_mod_mul_lt {M N R : ℕ} (hR : 0 < R) (h : (M % N) * R < M) :
    ((M % N : ℝ) / (M : ℝ)) < 1 / (R : ℝ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (by omega)
  have hM_real : (0 : ℝ) < M := by positivity
  have hR_real : (0 : ℝ) < R := by positivity
  rw [div_lt_div_iff₀ hM_real hR_real, one_mul, ← Nat.cast_mul]
  exact_mod_cast h

/-- If each attempted split $i < h$ has rejection rate $\varepsilon_i \in [0, 1/R]$, the
probability $\prod_{i=0}^{h-1} \varepsilon_i$ of $h$ consecutive rejections is at most $R^{-h}$. -/
theorem prod_rejRate_le_inv_pow {R : ℝ} (hR : 0 < R) {ε : ℕ → ℝ}
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1 / R) (h : ℕ) :
    (∏ i ∈ Finset.range h, ε i) ≤ (R⁻¹) ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.prod_range_succ, pow_succ]
    apply mul_le_mul ih
    · simpa only [one_div] using (hε h).2
    · exact (hε h).1
    · positivity

/-- For $R \ge 2$, the bound $R^{-h}$ on the probability of $h$ consecutive rejections in
Algorithm 1 tends to $0$ as $h \to \infty$, supporting almost-sure termination in
`BoundedDraw.lean`. -/
theorem tendsto_inv_pow_atTop_zero {R : ℝ} (hR : 2 ≤ R) :
    Tendsto (fun h : ℕ ↦ (R⁻¹) ^ h) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · positivity
  · exact inv_lt_one_of_one_lt₀ (by linarith)

/-- History-mixing lemma used to prove Proposition 2 (`\label{prop:draw-contract}`) in
`BoundedDraw.lean` (this lemma alone does not construct Algorithm 1):
given a draw $X$ and residual state $(Z', M')$ satisfying almost surely
$X < N$, $0 < M'$, and $Z' < M'$, together with the mixed joint factorization
$\mu(\{X = x, Z' = z', M' = m\} \cap Y^{-1}(E)) =
  \frac{1}{N} \frac{\mu\{M' = m\}}{m} \mu(Y^{-1}(E))$
for all $m > 0$, $x < N$, $z' < m$, and measurable external events $E$, we obtain:
1. $X \sim \mathrm{Unif}([N])$,
2. $X$ is independent of $Y$, and
3. $(Z', M')$ is a uniform state independent of $(X, Y)$. -/
theorem boundedDraw_contract_of_conditional {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Z' M' : Ω → ℕ} {Y : Ω → α} {N : ℕ} (hN : 0 < N)
    (hae : ∀ᵐ ω ∂μ, X ω < N ∧ 0 < M' ω ∧ Z' ω < M' ω)
    (hjoint : ∀ m : ℕ, 0 < m → ∀ x < N, ∀ z' < m, ∀ E : Set α, MeasurableSet E →
      μ ({ω | X ω = x ∧ Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' E) =
        (1 / (N : ENNReal)) * (μ {ω | M' ω = m} / (m : ENNReal)) * μ (Y ⁻¹' E))
    (hX_meas : Measurable X) (hZ'_meas : Measurable Z')
    (hM'_meas : Measurable M') (hY_meas : Measurable Y) :
    IsUniformState μ X (fun _ ↦ N) ∧
      IndepFun X Y μ ∧
      IsUniformStateIndep μ Z' M' (fun ω ↦ (X ω, Y ω)) := by
  have hN_ne_zero : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_ne_top : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
  -- Step 1: Marginalize over X < N to get joint factorization of (Z', M') and Y.
  have hZ'M'_E : ∀ m : ℕ, 0 < m → ∀ z' < m, ∀ E : Set α, MeasurableSet E →
      μ ({ω | Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' E) =
        (μ {ω | M' ω = m} / (m : ENNReal)) * μ (Y ⁻¹' E) := by
    intro m hm z' hz' E hE
    have hae_union :
        ({ω | Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' E : Set Ω) =ᵐ[μ]
          ⋃ x ∈ Finset.range N, ({ω | X ω = x ∧ Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' E) := by
      filter_upwards [hae] with ω ⟨hX_lt, _, _⟩
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨X ω, hX_lt, ⟨rfl, h1⟩, h2⟩,
        fun ⟨_, _, ⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [measure_congr hae_union, measure_biUnion_finset]
    · rw [Finset.sum_congr rfl (fun x hx ↦ hjoint m hm x (Finset.mem_range.mp hx) z' hz' E hE),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
        one_div, ENNReal.mul_inv_cancel hN_ne_zero hN_ne_top, one_mul]
    · intro x₁ _ x₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      intro ω ⟨⟨⟨hx₁, _⟩, _⟩, ⟨⟨hx₂, _⟩, _⟩⟩
      exact hne (hx₁.symm.trans hx₂)
    · intro x _
      exact ((hX_meas (measurableSet_singleton _)).inter
        ((hZ'_meas (measurableSet_singleton _)).inter
          (hM'_meas (measurableSet_singleton _)))).inter (hY_meas hE)
  have hZ'M'_unif : IsUniformState μ Z' M' := by
    refine ⟨hae.mono fun ω hω ↦ hω.2, fun m hm z' hz' ↦ ?_⟩
    simpa using hZ'M'_E m hm z' hz' univ MeasurableSet.univ
  -- Step 2: Marginalize over z' < m and m > 0 to get joint factorization of X and Y.
  have hXM'_E : ∀ m : ℕ, 0 < m → ∀ x < N, ∀ E : Set α, MeasurableSet E →
      μ ({ω | X ω = x ∧ M' ω = m} ∩ Y ⁻¹' E) =
        (1 / (N : ENNReal)) * μ {ω | M' ω = m} * μ (Y ⁻¹' E) := by
    intro m hm x hx E hE
    have hm_ne_zero : (m : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hm_ne_top : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
    have hae_union :
        ({ω | X ω = x ∧ M' ω = m} ∩ Y ⁻¹' E : Set Ω) =ᵐ[μ]
          ⋃ z' ∈ Finset.range m, ({ω | X ω = x ∧ Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' E) := by
      filter_upwards [hae] with ω ⟨_, _, hZ'_lt⟩
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_iUnion, Finset.mem_range]
      refine ⟨fun ⟨⟨hx_eq, hm_eq⟩, hYE⟩ ↦ ⟨Z' ω, hm_eq ▸ hZ'_lt, ⟨hx_eq, rfl, hm_eq⟩, hYE⟩, ?_⟩
      rintro ⟨_, _, ⟨hx_eq, _, hm_eq⟩, hYE⟩
      exact ⟨⟨hx_eq, hm_eq⟩, hYE⟩
    rw [measure_congr hae_union, measure_biUnion_finset]
    · rw [Finset.sum_congr rfl (fun z' hz' ↦ hjoint m hm x hx z' (Finset.mem_range.mp hz') E hE),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        mul_left_comm (m : ENNReal), ENNReal.mul_div_cancel hm_ne_zero hm_ne_top]
    · intro z₁ _ z₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      intro ω ⟨⟨⟨_, hz₁, _⟩, _⟩, ⟨⟨_, hz₂, _⟩, _⟩⟩
      exact hne (hz₁.symm.trans hz₂)
    · intro z' _
      exact ((hX_meas (measurableSet_singleton _)).inter
        ((hZ'_meas (measurableSet_singleton _)).inter
          (hM'_meas (measurableSet_singleton _)))).inter (hY_meas hE)
  have htsum_M' : (∑' m : ℕ, μ {ω | M' ω = m}) = 1 := by
    have hunion : (⋃ m : ℕ, {ω | M' ω = m}) = univ := by
      ext ω
      simp
    have hdisj : Pairwise (fun m₁ m₂ : ℕ ↦ Disjoint {ω | M' ω = m₁} {ω | M' ω = m₂}) := by
      intro m₁ m₂ hne
      rw [Set.disjoint_iff]
      intro ω ⟨hm₁, hm₂⟩
      exact hne (hm₁.symm.trans hm₂)
    rw [← measure_iUnion hdisj (fun m ↦ hM'_meas (measurableSet_singleton m)),
      hunion, measure_univ]
  have hX_E : ∀ x < N, ∀ E : Set α, MeasurableSet E →
      μ ({ω | X ω = x} ∩ Y ⁻¹' E) = (1 / (N : ENNReal)) * μ (Y ⁻¹' E) := by
    intro x hx E hE
    have hunion : ({ω | X ω = x} ∩ Y ⁻¹' E) =
        ⋃ m : ℕ, ({ω | X ω = x ∧ M' ω = m} ∩ Y ⁻¹' E) := by
      ext ω
      simp
    have hdisj : Pairwise (fun m₁ m₂ : ℕ ↦
        Disjoint ({ω | X ω = x ∧ M' ω = m₁} ∩ Y ⁻¹' E)
          ({ω | X ω = x ∧ M' ω = m₂} ∩ Y ⁻¹' E)) := by
      intro m₁ m₂ hne
      rw [Set.disjoint_iff]
      intro ω ⟨⟨⟨_, hm₁⟩, _⟩, ⟨⟨_, hm₂⟩, _⟩⟩
      exact hne (hm₁.symm.trans hm₂)
    rw [hunion, measure_iUnion hdisj (fun m ↦
      ((hX_meas (measurableSet_singleton _)).inter
        (hM'_meas (measurableSet_singleton _))).inter (hY_meas hE))]
    have hterm : ∀ m : ℕ, μ ({ω | X ω = x ∧ M' ω = m} ∩ Y ⁻¹' E) =
        (1 / (N : ENNReal)) * μ {ω | M' ω = m} * μ (Y ⁻¹' E) := by
      intro m
      by_cases hm : 0 < m
      · exact hXM'_E m hm x hx E hE
      · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
        subst hm0
        have hM0 := hZ'M'_unif.measure_modulus_zero
        have hXM0 : μ ({ω | X ω = x ∧ M' ω = 0} ∩ Y ⁻¹' E) = 0 := by
          apply measure_mono_null _ hM0
          intro ω ⟨⟨_, hm⟩, _⟩
          exact hm
        simp [hM0, hXM0]
    simp_rw [hterm, mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, htsum_M', one_mul]
  have hX_unif : IsUniformState μ X (fun _ ↦ N) := by
    rw [isUniformState_const_iff μ X hN]
    refine ⟨hae.mono fun ω hω ↦ hω.1, fun x hx ↦ ?_⟩
    simpa using hX_E x hx univ MeasurableSet.univ
  have hX_zero_of_ge : ∀ x : ℕ, N ≤ x → μ {ω | X ω = x} = 0 := by
    intro x hx
    apply measure_mono_null (t := {ω | ¬(X ω < N ∧ 0 < M' ω ∧ Z' ω < M' ω)})
    · intro ω hω
      change X ω = x at hω
      change ¬(X ω < N ∧ 0 < M' ω ∧ Z' ω < M' ω)
      omega
    · exact ae_iff.mp hae
  have hXY_indep : IndepFun X Y μ := by
    apply indepFun_of_measurable_of_preimage_singleton hX_meas hY_meas
    intro x E hE
    change μ ({ω | X ω = x} ∩ Y ⁻¹' E) = μ {ω | X ω = x} * μ (Y ⁻¹' E)
    by_cases hx : x < N
    · rw [hX_E x hx E hE, ((isUniformState_const_iff μ X hN).mp hX_unif).2 x hx]
    · have h0 := hX_zero_of_ge x (not_lt.mp hx)
      have h0_inter : μ ({ω | X ω = x} ∩ Y ⁻¹' E) = 0 :=
        measure_mono_null inter_subset_left h0
      simp [h0, h0_inter]
  -- Step 3: Prove IndepFun (Z', M') (X, Y) μ by slicing any measurable S : Set (ℕ × α) over x : ℕ.
  have h_atom_factor : ∀ (z' m x : ℕ) (E : Set α), MeasurableSet E →
      μ ({ω | X ω = x ∧ Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' E) =
        μ {ω | Z' ω = z' ∧ M' ω = m} * μ ({ω | X ω = x} ∩ Y ⁻¹' E) := by
    intro z' m x E hE
    by_cases hm : 0 < m
    · by_cases hz' : z' < m
      · by_cases hx : x < N
        · rw [hjoint m hm x hx z' hz' E hE, hZ'M'_unif.measure_eq_of_lt m hm z' hz',
            hX_E x hx E hE]
          ring
        · have h0 := hX_zero_of_ge x (not_lt.mp hx)
          have h0_XE : μ ({ω | X ω = x} ∩ Y ⁻¹' E) = 0 :=
            measure_mono_null inter_subset_left h0
          have h0_XZM : μ ({ω | X ω = x ∧ Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' E) = 0 := by
            apply measure_mono_null _ h0
            intro ω ⟨⟨hx_eq, _⟩, _⟩
            exact hx_eq
          simp [h0_XE, h0_XZM]
      · have h0 := hZ'M'_unif.measure_eq_zero_of_le (not_lt.mp hz')
        have h0_XZM : μ ({ω | X ω = x ∧ Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' E) = 0 := by
          apply measure_mono_null _ h0
          intro ω ⟨⟨_, hz_eq, hm_eq⟩, _⟩
          exact ⟨hz_eq, hm_eq⟩
        simp [h0, h0_XZM]
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst hm0
      have h0 := hZ'M'_unif.measure_eq_zero_of_le (Nat.zero_le z')
      have h0_XZM : μ ({ω | X ω = x ∧ Z' ω = z' ∧ M' ω = 0} ∩ Y ⁻¹' E) = 0 := by
        apply measure_mono_null _ h0
        intro ω ⟨⟨_, hz_eq, hm_eq⟩, _⟩
        exact ⟨hz_eq, hm_eq⟩
      simp [h0, h0_XZM]
  have hZ'M'_XY_indep : IndepFun (fun ω ↦ (Z' ω, M' ω)) (fun ω ↦ (X ω, Y ω)) μ := by
    apply indepFun_of_measurable_of_preimage_singleton
      (hZ'_meas.prodMk hM'_meas) (hX_meas.prodMk hY_meas)
    rintro ⟨z', m⟩ S hS
    have hpreZM : (fun ω ↦ (Z' ω, M' ω)) ⁻¹' {(z', m)} = {ω | Z' ω = z' ∧ M' ω = m} := by
      ext ω
      simp [Prod.ext_iff]
    have hS_slice : ∀ x : ℕ, MeasurableSet (Prod.mk x ⁻¹' S) :=
      fun x ↦ measurable_prodMk_left hS
    have hpreXY : (fun ω ↦ (X ω, Y ω)) ⁻¹' S =
        ⋃ x : ℕ, ({ω | X ω = x} ∩ Y ⁻¹' (Prod.mk x ⁻¹' S)) := by
      ext ω
      simp
    have hpreZMS : ((fun ω ↦ (Z' ω, M' ω)) ⁻¹' {(z', m)} ∩ (fun ω ↦ (X ω, Y ω)) ⁻¹' S) =
        ⋃ x : ℕ, ({ω | X ω = x ∧ Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' (Prod.mk x ⁻¹' S)) := by
      ext ω
      simp [and_assoc]
    have hdisj1 : Pairwise (fun x₁ x₂ : ℕ ↦
        Disjoint ({ω | X ω = x₁} ∩ Y ⁻¹' (Prod.mk x₁ ⁻¹' S))
          ({ω | X ω = x₂} ∩ Y ⁻¹' (Prod.mk x₂ ⁻¹' S))) := by
      intro x₁ x₂ hne
      rw [Set.disjoint_iff]
      intro ω ⟨⟨hx₁, _⟩, ⟨hx₂, _⟩⟩
      exact hne (hx₁.symm.trans hx₂)
    have hdisj2 : Pairwise (fun x₁ x₂ : ℕ ↦
        Disjoint ({ω | X ω = x₁ ∧ Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' (Prod.mk x₁ ⁻¹' S))
          ({ω | X ω = x₂ ∧ Z' ω = z' ∧ M' ω = m} ∩ Y ⁻¹' (Prod.mk x₂ ⁻¹' S))) := by
      intro x₁ x₂ hne
      rw [Set.disjoint_iff]
      intro ω ⟨⟨⟨hx₁, _⟩, _⟩, ⟨⟨hx₂, _⟩, _⟩⟩
      exact hne (hx₁.symm.trans hx₂)
    rw [hpreZMS, measure_iUnion hdisj2 (fun x ↦
      ((hX_meas (measurableSet_singleton _)).inter
        ((hZ'_meas (measurableSet_singleton _)).inter
          (hM'_meas (measurableSet_singleton _)))).inter (hY_meas (hS_slice x))),
      hpreZM, hpreXY, measure_iUnion hdisj1 (fun x ↦
        (hX_meas (measurableSet_singleton _)).inter (hY_meas (hS_slice x)))]
    simp_rw [h_atom_factor z' m _ _ (hS_slice _), ENNReal.tsum_mul_left]
  exact ⟨hX_unif, hXY_indep, hZ'M'_unif, hZ'M'_XY_indep⟩

/-- Accepted-branch split lemma supporting Proposition 2 (`\label{prop:draw-contract}`):
when a uniform state $(Z, M)$ independent of $Y$ has modulus divisible by $N \ge 1$ almost surely
(the exact acceptance condition $Z < qN$ where the accepted range has size $M = qN$), the split
$(X, Z', M') = (Z \bmod N, \lfloor Z / N \rfloor, M / N)$ returns $X \sim \mathrm{Unif}([N])$
independent of $Y$ and leaves a residual uniform state $(Z', M')$ independent of $(X, Y)$. -/
theorem acceptedSplit_uniform_and_indep {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z M : Ω → ℕ} {Y : Ω → α} {N : ℕ}
    (hZMY : IsUniformStateIndep μ Z M Y) (hN : 0 < N)
    (hdvd : ∀ᵐ ω ∂μ, N ∣ M ω)
    (hZ_meas : Measurable Z) (hM_meas : Measurable M) (hY_meas : Measurable Y) :
    IsUniformState μ (fun ω ↦ Z ω % N) (fun _ ↦ N) ∧
      IndepFun (fun ω ↦ Z ω % N) Y μ ∧
      IsUniformStateIndep μ (fun ω ↦ Z ω / N) (fun ω ↦ M ω / N)
        (fun ω ↦ (Z ω % N, Y ω)) := by
  apply boundedDraw_contract_of_conditional hN
  · filter_upwards [hZMY.1.ae_lt, hdvd] with ω ⟨hM_pos, hZM_lt⟩ ⟨q, hq⟩
    have hq_pos : 0 < q := by
      have : 0 < N * q := hq ▸ hM_pos
      exact Nat.pos_of_mul_pos_left this
    have hdiv_M : M ω / N = q := by
      rw [hq, Nat.mul_div_right q hN]
    refine ⟨Nat.mod_lt _ hN, hdiv_M ▸ hq_pos, ?_⟩
    rw [hdiv_M, Nat.div_lt_iff_lt_mul hN, mul_comm q N, ← hq]
    exact hZM_lt
  · intro m hm x hx z' hz' E hE
    have hmN_pos : 0 < m * N := Nat.mul_pos hm hN
    have hz'Nx_lt : z' * N + x < m * N := by
      calc z' * N + x
        _ < z' * N + N := Nat.add_lt_add_left hx _
        _ = (z' + 1) * N := by ring
        _ ≤ m * N := Nat.mul_le_mul_right N hz'
    have h_ae_eq :
        ({ω | Z ω % N = x ∧ Z ω / N = z' ∧ M ω / N = m} ∩ Y ⁻¹' E : Set Ω) =ᵐ[μ]
          ({ω | Z ω = z' * N + x ∧ M ω = m * N} ∩ Y ⁻¹' E) := by
      filter_upwards [hdvd] with ω ⟨q, hq⟩
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨⟨hx_eq, hz'_eq, hm_eq⟩, hYE⟩
        have hM_eq : M ω = m * N := by
          rw [← hm_eq, hq, Nat.mul_div_right q hN, mul_comm]
        have hZ_eq : Z ω = z' * N + x := by
          rw [← hz'_eq, ← hx_eq, mul_comm (Z ω / N) N, Nat.div_add_mod]
        exact ⟨⟨hZ_eq, hM_eq⟩, hYE⟩
      · rintro ⟨⟨hZ_eq, hM_eq⟩, hYE⟩
        have hx_eq : Z ω % N = x := by
          rw [hZ_eq, mul_comm z' N, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
        have hz'_eq : Z ω / N = z' := by
          rw [hZ_eq, mul_comm z' N, Nat.mul_add_div hN, Nat.div_eq_of_lt hx, add_zero]
        have hm_eq : M ω / N = m := by
          rw [hM_eq, Nat.mul_div_left m hN]
        exact ⟨⟨hx_eq, hz'_eq, hm_eq⟩, hYE⟩
    have hM_ae_eq : ({ω | M ω / N = m} : Set Ω) =ᵐ[μ] {ω | M ω = m * N} := by
      filter_upwards [hdvd] with ω ⟨q, hq⟩
      constructor
      · intro hm_eq
        change M ω / N = m at hm_eq
        rw [← hm_eq, hq, Nat.mul_div_right q hN, mul_comm]
      · intro hM_eq
        change M ω = m * N at hM_eq
        rw [hM_eq, Nat.mul_div_left m hN]
    rw [measure_congr h_ae_eq, hZMY.measure_inter_preimage hmN_pos hz'Nx_lt hE,
      measure_congr hM_ae_eq]
    congr 1
    rw [mul_comm (1 / (N : ENNReal)), ennreal_div_nat_mul_one_div_nat, mul_comm N m]
  · exact (Measurable.of_discrete (f := fun z : ℕ ↦ z % N)).comp hZ_meas
  · exact (Measurable.of_discrete (f := fun z : ℕ ↦ z / N)).comp hZ_meas
  · exact (Measurable.of_discrete (f := fun m : ℕ ↦ m / N)).comp hM_meas
  · exact hY_meas

/-! ### Section 2.2: Branch-state loss -/

/-- Rejection probability $\varepsilon = s / M$ of an attempted split with modulus $M = qN + s$
(Section 2.2, Equation 7). -/
noncomputable def splitRejRate (s M : ℕ) : ℝ :=
  (s : ℝ) / (M : ℝ)

/-- Definitional equation for `splitRejRate`. -/
theorem splitRejRate_def (s M : ℕ) : splitRejRate s M = (s : ℝ) / (M : ℝ) := by rfl

/-- Unaccounted state-space loss $\ell_{\mathrm{acc}} = \log_2 M - \log_2(qN)$ on the accepted
branch of a split (Section 2.2, Equation 8). -/
noncomputable def accBranchLoss (M q N : ℕ) : ℝ :=
  Real.logb 2 M - Real.logb 2 (q * N)

/-- Definitional equation for `accBranchLoss`. -/
theorem accBranchLoss_def (M q N : ℕ) :
    accBranchLoss M q N = Real.logb 2 M - Real.logb 2 (q * N) := by rfl

/-- Unaccounted state-space loss $\ell_{\mathrm{rej}} = \log_2 M - \log_2 s$ on the rejected
branch of a split (Section 2.2, Equation 9). -/
noncomputable def rejBranchLoss (M s : ℕ) : ℝ :=
  Real.logb 2 M - Real.logb 2 s

/-- Definitional equation for `rejBranchLoss`. -/
theorem rejBranchLoss_def (M s : ℕ) :
    rejBranchLoss M s = Real.logb 2 M - Real.logb 2 s := by rfl

/-- Base-2 binary entropy function $H_2(p) = -p \log_2 p - (1 - p) \log_2(1 - p)$ in bits
(Section 2.2, Equation 10). -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

/-- Definitional equation for `binaryEntropy`. -/
theorem binaryEntropy_def (p : ℝ) :
    binaryEntropy p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by rfl

/-- `binaryEntropy` at $0$ is $0$. -/
@[simp, grind =]
theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

/-- `binaryEntropy` at $1$ is $0$. -/
@[simp, grind =]
theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

/-- Conversion between base-2 binary entropy $H_2(p)$ and Mathlib's natural-logarithm binary
entropy `Real.binEntropy p`: $H_2(p) = \mathrm{binEntropy}(p) / \ln 2$. -/
theorem binaryEntropy_eq_binEntropy_div_log_two (p : ℝ) :
    binaryEntropy p = Real.binEntropy p / Real.log 2 := by
  rw [binaryEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def, Real.logb, Real.logb]
  dsimp only
  ring

/-- Equation 8: For $M = qN + s$ with $qN > 0$, the accepted-branch state-space loss equals
$-\log_2(1 - \varepsilon)$ where $\varepsilon = s / M$. -/
theorem accBranchLoss_eq_neg_logb {M q N s : ℕ} (hM : M = q * N + s) (hqN : 0 < q * N) :
    accBranchLoss M q N = -Real.logb 2 (1 - splitRejRate s M) := by
  have hM_pos : 0 < M := by omega
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hqN_ne : ((q : ℝ) * (N : ℝ)) ≠ 0 := by
    rw [← Nat.cast_mul]
    exact Nat.cast_ne_zero.mpr hqN.ne'
  have h_one_sub : 1 - splitRejRate s M = ((q : ℝ) * (N : ℝ)) / (M : ℝ) := by
    rw [splitRejRate_def, one_sub_div hM_ne]
    congr 1
    have hM_cast : (M : ℝ) = (q : ℝ) * (N : ℝ) + (s : ℝ) := by exact_mod_cast hM
    linarith
  rw [accBranchLoss_def, h_one_sub, Real.logb_div hqN_ne hM_ne]
  ring

/-- Equation 9: For $s > 0$ and $M > 0$, the rejected-branch state-space loss equals
$-\log_2 \varepsilon$ where $\varepsilon = s / M$. -/
theorem rejBranchLoss_eq_neg_logb {M s : ℕ} (hs : 0 < s) (hM : 0 < M) :
    rejBranchLoss M s = -Real.logb 2 (splitRejRate s M) := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [rejBranchLoss_def, splitRejRate_def, Real.logb_div hs_ne hM_ne]
  ring

/-- For $M = qN + s$ with $qN > 0$, the accepted-branch loss $\ell_{\mathrm{acc}} \ge 0$. -/
theorem accBranchLoss_nonneg {M q N s : ℕ} (hM : M = q * N + s) (hqN : 0 < q * N) :
    0 ≤ accBranchLoss M q N := by
  rw [accBranchLoss_def, sub_nonneg]
  have hqN_pos : (0 : ℝ) < (q * N : ℕ) := by exact_mod_cast hqN
  have hle : ((q * N : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show q * N ≤ M by omega)
  simpa [Nat.cast_mul] using Real.logb_le_logb_of_le (by norm_num) hqN_pos hle

/-- For $0 < s \le M$, the rejected-branch loss $\ell_{\mathrm{rej}} \ge 0$. -/
theorem rejBranchLoss_nonneg {M s : ℕ} (hs : 0 < s) (hsM : s ≤ M) :
    0 ≤ rejBranchLoss M s := by
  rw [rejBranchLoss_def, sub_nonneg]
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hs) (by exact_mod_cast hsM)

/-- Equation 10 (`\label{eq:binary-entropy-loss}`): The expected state-space loss of one attempted
split with modulus $M = qN + s$ ($qN > 0$, $s > 0$) and rejection rate $\varepsilon = s / M$ is
exactly the binary entropy $H_2(\varepsilon)$:
$(1 - \varepsilon) \ell_{\mathrm{acc}} + \varepsilon \ell_{\mathrm{rej}} = H_2(\varepsilon)$. -/
theorem expectedSplitLoss_eq_binaryEntropy {M q N s : ℕ}
    (hM : M = q * N + s) (hqN : 0 < q * N) (hs : 0 < s) :
    (1 - splitRejRate s M) * accBranchLoss M q N + splitRejRate s M * rejBranchLoss M s =
      binaryEntropy (splitRejRate s M) := by
  have hM_pos : 0 < M := by omega
  rw [accBranchLoss_eq_neg_logb hM hqN, rejBranchLoss_eq_neg_logb hs hM_pos, binaryEntropy_def]
  ring

/-- Zero-remainder case ($s = 0$) of Equation 10 (`\label{eq:binary-entropy-loss}`): when
$M = qN$, both the expected split loss and $H_2(0)$ vanish. -/
theorem expectedSplitLoss_eq_binaryEntropy_of_zero {M q N : ℕ} (hM : M = q * N) :
    (1 - splitRejRate 0 M) * accBranchLoss M q N + splitRejRate 0 M * rejBranchLoss M 0 =
      binaryEntropy (splitRejRate 0 M) := by
  simp [splitRejRate_def, accBranchLoss_def, hM]

/-- Unified form of Equation 10 (`\label{eq:binary-entropy-loss}`) covering both $s = 0$ and
$s > 0$ for any split $M = qN + s$ with $qN > 0$. -/
theorem expectedSplitLoss_eq_binaryEntropy_of_add {M q N s : ℕ}
    (hM : M = q * N + s) (hqN : 0 < q * N) :
    (1 - splitRejRate s M) * accBranchLoss M q N + splitRejRate s M * rejBranchLoss M s =
      binaryEntropy (splitRejRate s M) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact expectedSplitLoss_eq_binaryEntropy_of_zero (by omega)
  · exact expectedSplitLoss_eq_binaryEntropy hM hqN hs

/-- Base-2 binary entropy $H_2$ is strictly increasing on $[0, 1/2]$. -/
theorem strictMonoOn_binaryEntropy_Icc :
    StrictMonoOn binaryEntropy (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [binaryEntropy_eq_binEntropy_div_log_two, binaryEntropy_eq_binEntropy_div_log_two]
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  have hx' : x ∈ Icc 0 2⁻¹ := by simpa [one_div] using hx
  have hy' : y ∈ Icc 0 2⁻¹ := by simpa [one_div] using hy
  exact Real.binEntropy_strictMonoOn hx' hy' hxy

/-- Base-2 binary entropy $H_2$ is monotone increasing on $[0, 1/2]$. -/
theorem monotoneOn_binaryEntropy_Icc :
    MonotoneOn binaryEntropy (Icc 0 (1 / 2)) :=
  strictMonoOn_binaryEntropy_Icc.monotoneOn

/-- Summability of the per-attempt expected branch-loss series
$\sum_{h=0}^\infty (\prod_{j=0}^{h-1} \varepsilon_j) H_2(\varepsilon_h)$ when $R \ge 2$ and
$\varepsilon_h \in [0, 1/R]$ for all $h$. -/
theorem summable_branchLoss {R : ℝ} (hR : 2 ≤ R) {ε : ℕ → ℝ}
    (hε : ∀ h, 0 ≤ ε h ∧ ε h ≤ 1 / R) :
    Summable (fun h : ℕ ↦ (∏ j ∈ Finset.range h, ε j) * binaryEntropy (ε h)) := by
  have hR_pos : 0 < R := by linarith
  have hinv_nonneg : 0 ≤ (1 / R : ℝ) := by positivity
  have hinv_lt_one : (1 / R : ℝ) < 1 := div_lt_one hR_pos |>.mpr (by linarith)
  have hinv_mem : (1 / R : ℝ) ∈ Icc 0 (1 / 2) :=
    ⟨hinv_nonneg, one_div_le_one_div_of_le (by norm_num) hR⟩
  refine Summable.of_nonneg_of_le (f := fun h : ℕ ↦ (1 / R) ^ h * binaryEntropy (1 / R))
    (fun h ↦ ?_) (fun h ↦ ?_)
    ((summable_geometric_of_lt_one hinv_nonneg hinv_lt_one).mul_right _)
  · apply mul_nonneg
    · exact Finset.prod_nonneg fun j _ ↦ (hε j).1
    · have hmem : ε h ∈ Icc 0 (1 / 2) :=
        ⟨(hε h).1, (hε h).2.trans hinv_mem.2⟩
      simpa using monotoneOn_binaryEntropy_Icc ⟨le_rfl, by norm_num⟩ hmem (hε h).1
  · apply mul_le_mul
    · simpa [one_div] using prod_rejRate_le_inv_pow hR_pos hε h
    · have hmem : ε h ∈ Icc 0 (1 / 2) :=
        ⟨(hε h).1, (hε h).2.trans hinv_mem.2⟩
      exact monotoneOn_binaryEntropy_Icc hmem hinv_mem (hε h).2
    · have hmem : ε h ∈ Icc 0 (1 / 2) :=
        ⟨(hε h).1, (hε h).2.trans hinv_mem.2⟩
      simpa using monotoneOn_binaryEntropy_Icc ⟨le_rfl, by norm_num⟩ hmem (hε h).1
    · positivity

/-- Deterministic geometric-domination series bound corresponding to Equation 11
(`\label{eq:range-loss-bound}`; the measure-theoretic expected total branch-state loss bound for
Algorithm 1 is proved in `BranchLoss.lean`): when $R \ge 2$ and every rejection rate satisfies
$\varepsilon_h \in [0, 1/R]$,
$\sum_{h=0}^\infty (\prod_{j=0}^{h-1} \varepsilon_j) H_2(\varepsilon_h) \le
  \frac{H_2(1/R)}{1 - 1/R}$. -/
theorem totalBranchLoss_le {R : ℝ} (hR : 2 ≤ R) {ε : ℕ → ℝ}
    (hε : ∀ h, 0 ≤ ε h ∧ ε h ≤ 1 / R) :
    (∑' h : ℕ, (∏ j ∈ Finset.range h, ε j) * binaryEntropy (ε h)) ≤
      binaryEntropy (1 / R) / (1 - 1 / R) := by
  have hR_pos : 0 < R := by linarith
  have hinv_nonneg : 0 ≤ (1 / R : ℝ) := by positivity
  have hinv_lt_one : (1 / R : ℝ) < 1 := div_lt_one hR_pos |>.mpr (by linarith)
  have hinv_mem : (1 / R : ℝ) ∈ Icc 0 (1 / 2) :=
    ⟨hinv_nonneg, one_div_le_one_div_of_le (by norm_num) hR⟩
  have hgeom : Summable (fun h : ℕ ↦ (1 / R) ^ h * binaryEntropy (1 / R)) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt_one).mul_right _
  calc (∑' h : ℕ, (∏ j ∈ Finset.range h, ε j) * binaryEntropy (ε h))
    _ ≤ ∑' h : ℕ, (1 / R) ^ h * binaryEntropy (1 / R) := by
      refine (summable_branchLoss hR hε).tsum_le_tsum (fun h ↦ ?_) hgeom
      apply mul_le_mul
      · simpa [one_div] using prod_rejRate_le_inv_pow hR_pos hε h
      · have hmem : ε h ∈ Icc 0 (1 / 2) :=
          ⟨(hε h).1, (hε h).2.trans hinv_mem.2⟩
        exact monotoneOn_binaryEntropy_Icc hmem hinv_mem (hε h).2
      · have hmem : ε h ∈ Icc 0 (1 / 2) :=
          ⟨(hε h).1, (hε h).2.trans hinv_mem.2⟩
        simpa using monotoneOn_binaryEntropy_Icc ⟨le_rfl, by norm_num⟩ hmem (hε h).1
      · positivity
    _ = (∑' h : ℕ, (1 / R) ^ h) * binaryEntropy (1 / R) := tsum_mul_right
    _ = (1 - 1 / R)⁻¹ * binaryEntropy (1 / R) := by
      rw [tsum_geometric_of_lt_one hinv_nonneg hinv_lt_one]
    _ = binaryEntropy (1 / R) / (1 - 1 / R) := by ring

end Papers.arxiv_2607_14302
