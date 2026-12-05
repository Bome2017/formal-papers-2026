module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kebande, "Stringology Based
   Cryptology", arXiv:2604.16669, https://arxiv.org/abs/2604.16669. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Core Definitions for Stringology-Based Cryptology (`arXiv:2604.16669`)

Canonical Mathlib definitions for the mathematical objects, equations, and pattern-extraction
algorithm introduced in Victor Kebande, *"Stringology Based Cryptology"* (`arXiv:2604.16669`,
`main.tex`):

## Main definitions

- `BitSeq`, `uniformBitSeqPMF`, `keystreamDist`: binary sequences `{0, 1}^n`, the uniform
  distribution `U_n`, and keystream generator output distribution `G(K, N) → S`
  (Equation (1), `main.tex:131–135`).
- `substring`, `patternFreq`, `normalizedPatternFreq`: length-`m` contiguous windows
  `S_{i:i+m-1}`, pattern occurrence count `f(P, S)` (Equations (2) and (5),
  `main.tex:143–145, 276–281`), and normalized empirical pattern frequency (`main.tex:326–353`).
- `algorithm1RawCounts`, `algorithm1PatternExtraction`: executable sliding-window pattern
  extraction procedure (`Algorithm 1`, `main.tex:330–346`).
- `acceptProb`, `distinguishingAdv`, `challengeWinProb`, `bayesDistinguisher`: threat model,
  distinguishing advantage `Adv_A` (Equation (3), `main.tex:204–210`), challenge-oracle game,
  and optimal Bayes distinguisher.
- `FeatureMap`, `sbcPatternFeatureMap`: SBC feature extraction map `Φ : {0, 1}^n → ℝ^d`
  (Equations (4) and (6), `main.tex:260–290`).
- `IsProbDist`, `uniformDist`, `deviationMetric`, `pmfDeviation`, `patternEntropy`,
  `discreteKLDiv`: finite probability distributions, the `L¹` deviation metric `D` (Equation (7),
  `main.tex:384–386`), base-2 Shannon pattern entropy `H` (Equation (8), `main.tex:479–481`),
  and discrete Kullback–Leibler divergence.
-/

public section

namespace Papers.arxiv_2604_16669

open scoped BigOperators

/-! ### Cryptographic sequences and keystream generators (Equation (1)) -/

/-- Binary sequences `{0, 1}^n` represented canonically as `Fin n → Bool` (`main.tex:135, 235`). -/
abbrev BitSeq (n : ℕ) : Type := Fin n → Bool

/-- Cardinality of the binary sequence space `{0, 1}^n`: `|BitSeq n| = 2^n`. -/
theorem card_bitSeq (n : ℕ) : Fintype.card (BitSeq n) = 2 ^ n := by
  simp [BitSeq]

/-- Construct a `PMF` on a finite type from nonnegative extended-real weights summing to `1`. -/
noncomputable def pmfOfFintype {α : Type*} [Fintype α] (f : α → ENNReal)
    (h : ∑ x : α, f x = 1) : PMF α :=
  ⟨f, h ▸ hasSum_fintype f⟩

/-- Pointwise evaluation of `pmfOfFintype`. -/
@[simp]
theorem pmfOfFintype_apply {α : Type*} [Fintype α] (f : α → ENNReal)
    (h : ∑ x : α, f x = 1) (x : α) : pmfOfFintype f h x = f x := by
  rfl

/-- Pushforward of a `PMF` along a function `f : α → β` via `PMF.bind` and `PMF.pure`. -/
noncomputable def pmfMap {α β : Type*} (f : α → β) (μ : PMF α) : PMF β :=
  μ.bind fun a ↦ PMF.pure (f a)

/-- Pointwise evaluation of `pmfMap`. -/
theorem pmfMap_apply {α β : Type*} [DecidableEq β] (f : α → β) (μ : PMF α) (b : β) :
    pmfMap f μ b = ∑' a : α, if b = f a then μ a else 0 := by
  simp only [pmfMap, PMF.bind_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]

/-- Associativity of `pmfMap` followed by `PMF.bind`. -/
theorem pmfMap_bind {α β γ : Type*} (f : α → β) (μ : PMF α) (g : β → PMF γ) :
    (pmfMap f μ).bind g = μ.bind fun a ↦ g (f a) := by
  simp [pmfMap, PMF.bind_bind, PMF.pure_bind]

/-- Uniform `PMF` on any nonempty finite type `α`. -/
noncomputable def pmfUniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  pmfOfFintype (fun _ ↦ (Fintype.card α : ENNReal)⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

/-- Pointwise evaluation of `pmfUniform`. -/
@[simp]
theorem pmfUniform_apply (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    pmfUniform α x = (Fintype.card α : ENNReal)⁻¹ := by
  rfl

/-- Uniform distribution `U_n` over `{0, 1}^n` (`main.tex:135, 204`). -/
noncomputable def uniformBitSeqPMF (n : ℕ) : PMF (BitSeq n) :=
  pmfUniform (BitSeq n)

/-- Output distribution of a keystream generator `G(K, N) → S` pushed forward from a joint
distribution `μ` over key-nonce pairs `(K, N)` (Equation (1), `main.tex:131–133`). -/
noncomputable def keystreamDist {K N : Type*} {n : ℕ} (G : K → N → BitSeq n)
    (μ : PMF (K × N)) : PMF (BitSeq n) :=
  pmfMap (fun kn ↦ G kn.1 kn.2) μ

/-- Pointwise evaluation of `uniformBitSeqPMF`. -/
@[simp]
theorem uniformBitSeqPMF_apply (n : ℕ) (S : BitSeq n) :
    uniformBitSeqPMF n S = (Fintype.card (BitSeq n) : ENNReal)⁻¹ := by
  rfl

/-- Evaluation of `uniformBitSeqPMF` in `ℝ`: every length-`n` binary sequence has mass `(2^n)⁻¹`. -/
theorem toReal_uniformBitSeqPMF_apply (n : ℕ) (S : BitSeq n) :
    (uniformBitSeqPMF n S).toReal = ((2 : ℝ) ^ n)⁻¹ := by
  rw [uniformBitSeqPMF_apply, ENNReal.toReal_inv, card_bitSeq, ENNReal.toReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Evaluation of `keystreamDist` via `pmfMap`. -/
theorem keystreamDist_eq_map {K N : Type*} {n : ℕ} (G : K → N → BitSeq n)
    (μ : PMF (K × N)) : keystreamDist G μ = pmfMap (fun kn ↦ G kn.1 kn.2) μ := by
  rfl

/-! ### Substrings, pattern occurrences, and Algorithm 1 (Equations (2), (5), Alg. 1) -/

/-- The contiguous length-`m` substring `S_{i : i+m-1}` starting at 0-based index
`i : Fin (n - m + 1)` (`main.tex:144, 283`), guarded by `hm : m ≤ n` so `i + j < n`. -/
def substring {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) (i : Fin (n - m + 1)) : BitSeq m :=
  fun j ↦ S ⟨i.val + j.val, by omega⟩

/-- Coordinate evaluation of `substring`. -/
@[simp]
theorem substring_apply {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) (i : Fin (n - m + 1))
    (j : Fin m) : substring hm S i j = S ⟨i.val + j.val, by omega⟩ := by
  rfl

/-- Number of occurrences `f(P, S) = |{ i | S_{i:i+m-1} = P }|` of pattern `P` of length `m` in
sequence `S` of length `n` (Equations (2) and (5), `main.tex:143–145, 276–281`). -/
def patternFreq {n m : ℕ} (hm : m ≤ n) (P : BitSeq m) (S : BitSeq n) : ℕ :=
  (Finset.univ.filter fun i : Fin (n - m + 1) ↦ substring hm S i = P).card

/-- Card formula characterizing `patternFreq`. -/
theorem patternFreq_eq_card {n m : ℕ} (hm : m ≤ n) (P : BitSeq m) (S : BitSeq n) :
    patternFreq hm P S =
      (Finset.univ.filter fun i : Fin (n - m + 1) ↦ substring hm S i = P).card := by
  rfl

/-- Normalized empirical frequency `f(P, S) / (n - m + 1)` of pattern `P` across all `n - m + 1`
sliding windows of `S` (`main.tex:326, 342, 353`). -/
noncomputable def normalizedPatternFreq {n m : ℕ} (hm : m ≤ n) (S : BitSeq n)
    (P : BitSeq m) : ℝ :=
  (patternFreq hm P S : ℝ) / ((n - m + 1 : ℕ) : ℝ)

/-- Ratio formula characterizing `normalizedPatternFreq`. -/
theorem normalizedPatternFreq_eq_div {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) (P : BitSeq m) :
    normalizedPatternFreq hm S P = (patternFreq hm P S : ℝ) / ((n - m + 1 : ℕ) : ℝ) := by
  rfl

/-- Raw frequency table computed by the sliding-window loop in Algorithm 1
(`\label{alg:pattern}`, `main.tex:330–340`). -/
def algorithm1RawCounts {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) : BitSeq m → ℕ :=
  (List.finRange (n - m + 1)).foldl
    (fun table i ↦ Function.update table (substring hm S i) (table (substring hm S i) + 1))
    (fun _ ↦ 0)

/-- Fold characterization of `algorithm1RawCounts`. -/
theorem algorithm1RawCounts_eq_foldl {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) :
    algorithm1RawCounts hm S =
      (List.finRange (n - m + 1)).foldl
        (fun table i ↦ Function.update table (substring hm S i) (table (substring hm S i) + 1))
        (fun _ ↦ 0) := by
  rfl

/-- Algorithm 1 (`Stringology Pattern Extraction`, `main.tex:330–346`):
scans all `|S| - m + 1` length-`m` windows of `S`, accumulates counts in a frequency table `F`,
and normalizes `F` by `|S| - m + 1`. -/
noncomputable def algorithm1PatternExtraction {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) :
    BitSeq m → ℝ :=
  fun P ↦ (algorithm1RawCounts hm S P : ℝ) / ((n - m + 1 : ℕ) : ℝ)

/-- Ratio characterization of `algorithm1PatternExtraction`. -/
theorem algorithm1PatternExtraction_apply {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) (P : BitSeq m) :
    algorithm1PatternExtraction hm S P =
      (algorithm1RawCounts hm S P : ℝ) / ((n - m + 1 : ℕ) : ℝ) := by
  rfl

/-! ### Threat model, distinguishing advantage, and SBC feature maps (Equations (3), (4), (6)) -/

/-- Acceptance probability `Pr[A(S) = 1]` of a probabilistic adversary `A : α → PMF Bool` on a
distribution `μ : PMF α` (`main.tex:207–209`). -/
noncomputable def acceptProb {α : Type*} (μ : PMF α) (A : α → PMF Bool) : ℝ :=
  ((μ.bind A) true).toReal

/-- Evaluation of `acceptProb` via `PMF.bind`. -/
theorem acceptProb_eq_toReal_bind {α : Type*} (μ : PMF α) (A : α → PMF Bool) :
    acceptProb μ A = ((μ.bind A) true).toReal := by
  rfl

/-- Distinguishing advantage `Adv_A = |Pr[A(S_c) = 1] - Pr[A(S_r) = 1]|` of a probabilistic
adversary `A` between cryptographic distribution `μc` and random distribution `μr`
(Equation (3), `main.tex:208–210`). -/
noncomputable def distinguishingAdv {α : Type*} (μc μr : PMF α) (A : α → PMF Bool) : ℝ :=
  |acceptProb μc A - acceptProb μr A|

/-- Distinguishing advantage as an absolute difference of acceptance probabilities. -/
theorem distinguishingAdv_eq_abs {α : Type*} (μc μr : PMF α) (A : α → PMF Bool) :
    distinguishingAdv μc μr A = |acceptProb μc A - acceptProb μr A| := by
  rfl

/-- Winning probability of adversary `A` in the challenge-oracle game (`main.tex:204–207`):
the oracle samples `b ∈ {0, 1}` uniformly, returns `S_c` when `b = false` (`0`) and `S_r` when
`b = true` (`1`), and `A` wins if it outputs `true` (`1`, cryptographic) on `S_c` or `false` (`0`,
random) on `S_r`. -/
noncomputable def challengeWinProb {α : Type*} (μc μr : PMF α) (A : α → PMF Bool) : ℝ :=
  (acceptProb μc A + (1 - acceptProb μr A)) / 2

/-- Closed-form expression for `challengeWinProb`. -/
theorem challengeWinProb_eq {α : Type*} (μc μr : PMF α) (A : α → PMF Bool) :
    challengeWinProb μc μr A = (acceptProb μc A + (1 - acceptProb μr A)) / 2 := by
  rfl

/-- Optimal deterministic Bayes distinguisher returning `true` iff `μr x ≤ μc x`. -/
noncomputable def bayesDistinguisher {α : Type*} (μc μr : PMF α) : α → PMF Bool :=
  fun x ↦ by
    classical
    exact PMF.pure (decide (μr x ≤ μc x))

/-- Pointwise behavior of `bayesDistinguisher` on `true`. -/
theorem bayesDistinguisher_apply_true {α : Type*} (μc μr : PMF α) (x : α) :
    bayesDistinguisher μc μr x true = by
      classical
      exact if μr x ≤ μc x then 1 else 0 := by
  classical
  simp only [bayesDistinguisher, PMF.pure_apply]
  by_cases h : μr x ≤ μc x <;> simp [h]

/-- SBC feature extraction mapping `Φ : {0, 1}^n → ℝ^d` producing a `d`-dimensional feature vector
`X = (x_1, ..., x_d)` (Equations (4) and (6), `main.tex:260–262, 288–290`). -/
abbrev FeatureMap (n d : ℕ) : Type := BitSeq n → (Fin d → ℝ)

/-- Concrete SBC normalized pattern-frequency feature map extracting the full length-`m` pattern
frequency profile from a binary sequence `S` (Equations (4)–(6) and Algorithm 1,
`main.tex:260–290, 330–346`). -/
noncomputable def sbcPatternFeatureMap {n m : ℕ} (hm : m ≤ n) : BitSeq n → (BitSeq m → ℝ) :=
  fun S ↦ normalizedPatternFreq hm S

/-- Evaluation of `sbcPatternFeatureMap`. -/
theorem sbcPatternFeatureMap_apply {n m : ℕ} (hm : m ≤ n) (S : BitSeq n) (P : BitSeq m) :
    sbcPatternFeatureMap hm S P = normalizedPatternFreq hm S P := by
  rfl

/-! ### Finite distributions, deviation metric, and pattern entropy (Equations (7) and (8)) -/

/-- A real-valued function `p : α → ℝ` on a finite type `α` is a probability distribution if it is
everywhere nonnegative and sums to `1`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x : α, 0 ≤ p x) ∧ ∑ x : α, p x = 1

/-- Characterization of `IsProbDist`. -/
theorem isProbDist_iff {α : Type*} [Fintype α] {p : α → ℝ} :
    IsProbDist p ↔ (∀ x : α, 0 ≤ p x) ∧ ∑ x : α, p x = 1 := by
  rfl

/-- Nonnegativity of entries of a probability distribution. -/
theorem IsProbDist.nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) (x : α) :
    0 ≤ p x :=
  hp.1 x

/-- Normalization to `1` of a probability distribution. -/
theorem IsProbDist.sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    ∑ x : α, p x = 1 :=
  hp.2

/-- Every entry of a probability distribution is at most `1`. -/
theorem IsProbDist.le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) (x : α) :
    p x ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun y _ ↦ hp.nonneg y) (Finset.mem_univ x)

/-- Uniform real-valued distribution `x ↦ |α|⁻¹` on a finite type `α`. -/
noncomputable def uniformDist (α : Type*) [Fintype α] : α → ℝ :=
  fun _ ↦ (Fintype.card α : ℝ)⁻¹

/-- Pointwise evaluation of `uniformDist`. -/
@[simp]
theorem uniformDist_apply (α : Type*) [Fintype α] (x : α) :
    uniformDist α x = (Fintype.card α : ℝ)⁻¹ := by
  rfl

/-- On a nonempty finite type `α`, `uniformDist α` is a probability distribution. -/
theorem isProbDist_uniformDist (α : Type*) [Fintype α] [Nonempty α] :
    IsProbDist (uniformDist α) := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [uniformDist_apply]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [uniformDist, hcard]

/-- On `BitSeq m`, `uniformDist (BitSeq m)` assigns exact probability `(2^m)⁻¹` to every pattern. -/
theorem uniformDist_bitSeq_apply (m : ℕ) (P : BitSeq m) :
    uniformDist (BitSeq m) P = ((2 : ℝ) ^ m)⁻¹ := by
  rw [uniformDist_apply, card_bitSeq, Nat.cast_pow, Nat.cast_ofNat]

/-- Deviation metric `D = ∑_P |f_c(P) - f_r(P)|` between two pattern frequency distributions
(Equation (7), `main.tex:384–386`). -/
def deviationMetric {α : Type*} [Fintype α] (fc fr : α → ℝ) : ℝ :=
  ∑ P : α, |fc P - fr P|

/-- Sum formula characterizing `deviationMetric`. -/
theorem deviationMetric_eq_sum {α : Type*} [Fintype α] (fc fr : α → ℝ) :
    deviationMetric fc fr = ∑ P : α, |fc P - fr P| := by
  rfl

/-- Deviation metric between two probability mass functions `μ, ν : PMF α`. -/
noncomputable def pmfDeviation {α : Type*} [Fintype α] (μ ν : PMF α) : ℝ :=
  deviationMetric (fun x ↦ (μ x).toReal) (fun x ↦ (ν x).toReal)

/-- Sum formula characterizing `pmfDeviation`. -/
theorem pmfDeviation_eq_sum {α : Type*} [Fintype α] (μ ν : PMF α) :
    pmfDeviation μ ν = ∑ x : α, |(μ x).toReal - (ν x).toReal| := by
  rfl

/-- Pattern Shannon entropy `H = - ∑_P p(P) * log₂ p(P)` in bits (Equation (8),
`main.tex:479–481`), using the standard convention `0 * log₂ 0 = 0` (`Real.logb 2 0 = 0`). -/
noncomputable def patternEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ P : α, p P * Real.logb 2 (p P)

/-- Sum formula characterizing `patternEntropy`. -/
theorem patternEntropy_eq_neg_sum {α : Type*} [Fintype α] (p : α → ℝ) :
    patternEntropy p = - ∑ P : α, p P * Real.logb 2 (p P) := by
  rfl

/-- Discrete Kullback–Leibler divergence `D_KL(p ‖ q) = ∑_x p(x) * log (p(x) / q(x))` in nats
on a finite alphabet `α`. -/
noncomputable def discreteKLDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, p x * Real.log (p x / q x)

/-- Sum formula characterizing `discreteKLDiv`. -/
theorem discreteKLDiv_eq_sum {α : Type*} [Fintype α] (p q : α → ℝ) :
    discreteKLDiv p q = ∑ x : α, p x * Real.log (p x / q x) := by
  rfl

end Papers.arxiv_2604_16669
