module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelica Babei, Ujjawal Shah, Malick Kebe,
   "How Twist Class Redundancy Drives the Prediction of Traces of Frobenius of Elliptic Curves",
   arXiv:2605.14288, https://arxiv.org/abs/2605.14288. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2605_14288.EllipticTwists
public import Papers.arxiv_2605_14288.PerformanceMetrics

import Papers.arxiv_2605_14288.ClusteringMetrics

/-!
# Sign-Matching Classifiers, Quadratic-Twist Trace Recovery, and Twist-Hash Deduplication

This module formalizes under standard Lean axioms the sign-vector algebra, the keyed
sign-matching classifiers of Algorithms 1 and 2, exact deterministic quadratic-twist trace
recovery, 2-adic parity invariance across quadratic twists, and conductor-ordered twist-hash
deduplication:

1. **Sign vectors and relative sign patterns**: `realSign`, `intSign`, `traceSignVector`
   ($\mathrm{sgn}(E)$), `puncturedSignVector` ($\mathrm{sgn}(E, p)$), `relativeSignPattern`
   ($\mathrm{sgn}(E_1, E_2)$), and `targetSignRelation` ($\mathrm{sgn}_p(E_1, E_2)$).
2. **Keyed sign-matching classifiers (Algorithms 1 & 2)**: Step 0 empirical training distribution
   `empiricalTracePMF`, Step 1 lookup table `signLookupEntries` / `signLookupCount`, Step 2
   candidate vote aggregation `candidateVoteFreq`, deterministic unique-maximizer predictor
   `deterministicSignMatchingPredict`, and full probabilistic classifier `signMatchingPMF`
   specialized to `twistHash` (Algorithm 1) and $k$-largest-prime magnitude tuples `proxyKey`
   (Algorithm 2).
3. **Worked Section 3.1 examples & exact quadratic-twist recovery**: exact verification of the
   Step 1.1–1.4 and Step 2.1–2.5 $p = 5$ worked examples, exact deterministic recovery theorems
   (`deterministicSignMatchingPredict_eq_some_of_consistent`,
   `signMatchingPMF_eq_pure_of_consistent`), and intended-domain instantiation on `11.a2`
   (`intended_domain_twistHash_signMatching_recovery`).
4. **Beyond-twist parity invariance & `ECQ7` deduplication**: parity invariance
   $a_p(E^{(d)}) \equiv a_p(E) \pmod 2$ at odd good-reduction primes, and conductor-ordered
   twist-hash deduplication `dedupByTwistHash` yielding unique minimal-conductor representatives
   per twist hash.

## Main declarations

- `Papers.arxiv_2605_14288.realSign`, `Papers.arxiv_2605_14288.intSign`,
  `Papers.arxiv_2605_14288.traceSignVector`, `Papers.arxiv_2605_14288.puncturedSignVector`,
  `Papers.arxiv_2605_14288.relativeSignPattern`,
  `Papers.arxiv_2605_14288.targetSignRelation`: sign functions and punctured sign tuples.
- `Papers.arxiv_2605_14288.empiricalTracePMF`, `Papers.arxiv_2605_14288.signLookupCount`,
  `Papers.arxiv_2605_14288.candidateVoteFreq`,
  `Papers.arxiv_2605_14288.deterministicSignMatchingPredict`,
  `Papers.arxiv_2605_14288.signMatchingPMF`,
  `Papers.arxiv_2605_14288.signMatchingPMF_eq_pure_of_deterministic`: keyed sign-matching
  classifier pipeline.
- `Papers.arxiv_2605_14288.twistHashDeterministicPredict`,
  `Papers.arxiv_2605_14288.twistHashSignMatchingPMF`,
  `Papers.arxiv_2605_14288.largestPrimesBelow100`, `Papers.arxiv_2605_14288.proxyKey`,
  `Papers.arxiv_2605_14288.proxyDeterministicPredict`,
  `Papers.arxiv_2605_14288.proxySignMatchingPMF`: Algorithms 1 and 2 specializations.
- `Papers.arxiv_2605_14288.deterministicSignMatchingPredict_eq_some_of_consistent`,
  `Papers.arxiv_2605_14288.intended_domain_twistHash_signMatching_recovery`: exact deterministic
  trace recovery and rational elliptic-curve witness.
- `Papers.arxiv_2605_14288.frobeniusTraceAt_quadraticTwistBy_mod_two`,
  `Papers.arxiv_2605_14288.dedupByTwistHash`,
  `Papers.arxiv_2605_14288.nodup_map_twistHash_dedupByTwistHash`,
  `Papers.arxiv_2605_14288.curveConductorNorm_le_of_mem_dedupByTwistHash`: 2-adic parity
  invariance and conductor-ordered twist-hash deduplication.

## Source correspondence

- `twists.tex`:
  - Section 2.5 (`\label{subsec: notation}`, lines 334–351): `realSign`, `intSign`,
    `traceSignVector`, `puncturedSignVector`.
  - Section 3.1 (`\label{subsec: twists_exp1}`, lines 376–513):
    Step 0/1/2 pipeline, worked examples at $p = 5$, and twist-hash classifier.
  - Section 3.3 (lines 540–587): $k$-largest-prime proxy keys `proxyKey` and proxy classifier.
  - Section 4.1 (`\label{subsec: unseen}`, lines 592–629):
    parity invariance $a_p(E^{(d)}) \equiv a_p(E) \pmod 2$.
  - Section 4.2 (lines 630–635): `dedupByTwistHash` conductor-ordered twist-hash deduplication.
  - Appendix (`\label{alg:sign_matching_j}`, lines 780–909):
    Algorithms 1 and 2.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2605_14288

/-! ### 1. Sign Functions, Sign Vectors, and Relative Sign Patterns -/

section SignVectors

/-- The three-valued real sign function $\mathrm{sgn}(x) \in \{1, -1, 0\}$. -/
noncomputable def realSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `realSign`. -/
theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by
  rfl

@[simp, grind =]
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign_def, hx]

@[simp, grind =]
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign_def, hx, not_lt.mpr hx.le]

@[simp, grind =]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign_def]

/-- The three-valued integer sign function $\mathrm{sgn}(n) \in \{1, -1, 0\}$. -/
def intSign (n : ℤ) : ℤ :=
  if 0 < n then 1 else if n < 0 then -1 else 0

/-- Definitional unfolding of `intSign`. -/
theorem intSign_def (n : ℤ) :
    intSign n = if 0 < n then 1 else if n < 0 then -1 else 0 := by
  rfl

@[simp, grind =]
theorem intSign_of_pos {n : ℤ} (hn : 0 < n) : intSign n = 1 := by
  simp [intSign_def, hn]

@[simp, grind =]
theorem intSign_of_neg {n : ℤ} (hn : n < 0) : intSign n = -1 := by
  simp [intSign_def, hn, not_lt.mpr hn.le]

@[simp, grind =]
theorem intSign_zero : intSign 0 = 0 := by
  simp [intSign_def]

/-- Compatibility of `realSign` and `intSign` on integer casts. -/
@[simp, grind =]
theorem realSign_intCast (n : ℤ) : realSign (n : ℝ) = intSign n := by
  simp only [realSign_def, intSign_def, Int.cast_pos, Int.cast_lt_zero]

/-- Negation symmetry $\mathrm{sgn}(-n) = -\mathrm{sgn}(n)$. -/
@[simp, grind =]
theorem intSign_neg (n : ℤ) : intSign (-n) = -intSign n := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [intSign_of_neg hn, intSign_of_pos (neg_pos.mpr hn), neg_neg]
  · simp
  · rw [intSign_of_pos hn, intSign_of_neg (neg_lt_zero.mpr hn)]

/-- Multiplicativity $\mathrm{sgn}(a b) = \mathrm{sgn}(a)\,\mathrm{sgn}(b)$ on integers. -/
theorem intSign_mul (a b : ℤ) : intSign (a * b) = intSign a * intSign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [intSign_of_neg ha, intSign_of_neg hb, intSign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    norm_num
  · simp
  · rw [intSign_of_neg ha, intSign_of_pos hb, intSign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    norm_num
  · simp
  · simp
  · simp
  · rw [intSign_of_pos ha, intSign_of_neg hb, intSign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    norm_num
  · simp
  · rw [intSign_of_pos ha, intSign_of_pos hb, intSign_of_pos (mul_pos ha hb)]
    norm_num

/-- Multiplying an integer by its own sign recovers its absolute value:
$\mathrm{sgn}(n) n = |n|$. -/
theorem intSign_mul_self (n : ℤ) : intSign n * n = |n| := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [intSign_of_neg hn, abs_of_neg hn, neg_one_mul]
  · simp
  · rw [intSign_of_pos hn, abs_of_pos hn, one_mul]

/-- If $|a| = |b|$, then $(\mathrm{sgn}(a)\,\mathrm{sgn}(b)) \cdot b = a$. -/
theorem intSign_mul_intSign_mul_eq_of_abs_eq {a b : ℤ} (habs : |a| = |b|) :
    (intSign a * intSign b) * b = a := by
  rcases abs_eq_abs.mp habs with rfl | rfl
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [intSign_of_neg ha]; ring
    · simp
    · rw [intSign_of_pos ha]; ring
  · rw [intSign_neg]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [intSign_of_neg hb]; ring
    · simp
    · rw [intSign_of_pos hb]; ring

/-- Punctured 24-coordinate sign tuple $\mathrm{sgn}(v, \mathrm{idx})$ obtained from a 25-prime
trace vector $v : \mathrm{Fin}\,25 \to \mathbb{Z}$ by omitting coordinate `idx`. -/
def puncturedTupleSign (v : Fin 25 → ℤ) (idx : Fin 25) : Fin 24 → ℤ :=
  fun r ↦ intSign (v (idx.succAbove r))

/-- Pointwise relative sign pattern $\mathrm{sgn}(v_1, v_2; \mathrm{idx}) =
\mathrm{sgn}(v_1, \mathrm{idx}) \ast \mathrm{sgn}(v_2, \mathrm{idx})$. -/
def relSignPatternOfTuple (v₁ v₂ : Fin 25 → ℤ) (idx : Fin 25) : Fin 24 → ℤ :=
  fun r ↦ puncturedTupleSign v₁ idx r * puncturedTupleSign v₂ idx r

/-- Symmetry of `relSignPatternOfTuple` in its two trace vectors. -/
theorem relSignPatternOfTuple_comm (v₁ v₂ : Fin 25 → ℤ) (idx : Fin 25) :
    relSignPatternOfTuple v₁ v₂ idx = relSignPatternOfTuple v₂ v₁ idx := by
  ext r
  exact mul_comm _ _

/-- Target-prime sign relation $\mathrm{sgn}_p(v_1, v_2) = \mathrm{sgn}(v_1(\mathrm{idx})) \cdot
\mathrm{sgn}(v_2(\mathrm{idx}))$. -/
def targetSignRelationOfTuple (v₁ v₂ : Fin 25 → ℤ) (idx : Fin 25) : ℤ :=
  intSign (v₁ idx) * intSign (v₂ idx)

/-- The 25-prime Frobenius trace vector $(a_2(E), a_3(E), \dots, a_{97}(E))$ of an elliptic curve
$E/\mathbb{Q}$. -/
noncomputable def traceVector25 (E : WeierstrassCurve ℚ) : Fin 25 → ℤ :=
  fun i ↦ frobeniusTraceAt E (primesBelow100 i)

/-- The full 25-prime sign vector
$\mathrm{sgn}(E) = (\mathrm{sgn}(a_2), \dots, \mathrm{sgn}(a_{97}))$ of $E/\mathbb{Q}$. -/
noncomputable def traceSignVector (E : WeierstrassCurve ℚ) : Fin 25 → ℤ :=
  fun i ↦ intSign (frobeniusTraceAt E (primesBelow100 i))

/-- The punctured sign vector $\mathrm{sgn}(E, p)$ excluding the target prime `primesBelow100 idx`.
-/
noncomputable def puncturedSignVector (E : WeierstrassCurve ℚ) (idx : Fin 25) : Fin 24 → ℤ :=
  puncturedTupleSign (traceVector25 E) idx

/-- The relative sign pattern
$\mathrm{sgn}(E_1, E_2) = \mathrm{sgn}(E_1, p) \ast \mathrm{sgn}(E_2, p)$ at the known primes
$q \ne p$. -/
noncomputable def relativeSignPattern (E₁ E₂ : WeierstrassCurve ℚ) (idx : Fin 25) : Fin 24 → ℤ :=
  relSignPatternOfTuple (traceVector25 E₁) (traceVector25 E₂) idx

/-- The target sign relation $\mathrm{sgn}_p(E_1, E_2) = \mathrm{sgn}(a_p(E_1)) \cdot
\mathrm{sgn}(a_p(E_2))$. -/
noncomputable def targetSignRelation (E₁ E₂ : WeierstrassCurve ℚ) (idx : Fin 25) : ℤ :=
  targetSignRelationOfTuple (traceVector25 E₁) (traceVector25 E₂) idx

end SignVectors

/-! ### 2. Keyed Sign-Matching Classifier (Algorithms 1 & 2) -/

section KeyedClassifier

/-- Empirical probability mass function $\mathcal{P}(p)$ of a finite nonempty sample `S` under an
observable `f : ι → β`. -/
noncomputable def empiricalPMFOf {ι β : Type*} [DecidableEq β] (S : Finset ι) (hS : S.Nonempty)
    (f : ι → β) : PMF β :=
  PMF.ofFinset
    (fun b ↦ ((S.filter fun x ↦ f x = b).card : ℝ≥0∞) / (S.card : ℝ≥0∞))
    (S.image f)
    (by
      classical
      have hcard_pos : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
      have hcard_top : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum,
        ← Finset.card_biUnion (fun a _ b _ hab ↦
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2)),
        show (S.image f).biUnion (fun b ↦ S.filter fun x ↦ f x = b) = S by
          ext x; simp; tauto]
      exact ENNReal.mul_inv_cancel hcard_pos hcard_top)
    (fun b hb ↦ by
      have hempty : S.filter (fun x ↦ f x = b) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x hx hfx ↦ hb (Finset.mem_image.mpr ⟨x, hx, hfx⟩)
      simp [hempty])

/-- **Step 0 (Precomputation)**: empirical distribution $\mathcal{P}(p)$ of $a_p(E)$ on the
nonempty training set $X$. -/
noncomputable def empiricalTracePMF {ι : Type*} (X : Finset ι) (hX : X.Nonempty)
    (traces : ι → Fin 25 → ℤ) (idx : Fin 25) : PMF ℤ :=
  empiricalPMFOf X hX (fun e ↦ traces e idx)

/-- **Step 1 (Sign-Pattern Indexing)**: multiplicity of `(pat, s)` in the training lookup table
$L$, counting ordered training pairs $(E_1, E_2) \in X \times X$ sharing the same key with
$\mathrm{sgn}(E_1, E_2) = \mathrm{pat}$ and $\mathrm{sgn}_p(E_1, E_2) = s$. -/
def signLookupCount {ι κ : Type*} [DecidableEq κ] (X : Finset ι) (key : ι → κ)
    (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (pat : Fin 24 → ℤ) (s : ℤ) : ℕ :=
  ((X ×ˢ X).filter fun p ↦
    key p.1 = key p.2 ∧
      relSignPatternOfTuple (traces p.1) (traces p.2) idx = pat ∧
      targetSignRelationOfTuple (traces p.1) (traces p.2) idx = s).card

/-- Training curves matching a given key $k$. -/
def matchedTrainingSet {ι κ : Type*} [DecidableEq κ] (X : Finset ι) (key : ι → κ)
    (k : κ) : Finset ι :=
  X.filter fun e ↦ key e = k

/-- The three possible sign values $\{-1, 0, 1\}$. -/
def signAlphabet : Finset ℤ :=
  {-1, 0, 1}

/-- **Step 2 (Candidate Vote Frequency)**: aggregate vote count `freq[n]` accumulated over all
matched training curves $E_X \in X$ with $\mathrm{key}(E_X) = \mathrm{testKey}$ and all lookup
table pairs $(E_i, E_j)$ matching $\mathrm{sgn}(E_T, E_X)$ with $s \cdot a_p(E_X) = n$. -/
def candidateVoteFreq {ι κ : Type*} [DecidableEq κ] (X : Finset ι) (key : ι → κ)
    (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (testKey : κ) (testTraces : Fin 25 → ℤ)
    (n : ℤ) : ℕ :=
  ∑ eX ∈ matchedTrainingSet X key testKey,
    ∑ s ∈ signAlphabet,
      if s * traces eX idx = n then
        signLookupCount X key traces idx (relSignPatternOfTuple testTraces (traces eX) idx) s
      else 0

/-- Finite candidate support
$\{s \cdot a_p(E_X) : E_X \in \mathrm{matched}(X, k),\; s \in \{-1, 0, 1\}\}$. -/
def candidateSupport {ι κ : Type*} [DecidableEq κ] (X : Finset ι) (key : ι → κ)
    (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (testKey : κ) : Finset ℤ :=
  (matchedTrainingSet X key testKey ×ˢ signAlphabet).image fun p ↦ p.2 * traces p.1 idx

/-- Every integer $n$ with positive vote frequency belongs to `candidateSupport`. -/
theorem mem_candidateSupport_of_candidateVoteFreq_pos {ι κ : Type*} [DecidableEq κ] (X : Finset ι)
    (key : ι → κ) (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (testKey : κ)
    (testTraces : Fin 25 → ℤ) {n : ℤ}
    (hpos : 0 < candidateVoteFreq X key traces idx testKey testTraces n) :
    n ∈ candidateSupport X key traces idx testKey := by
  rw [candidateVoteFreq] at hpos
  obtain ⟨eX, heX, hsum_pos⟩ := Finset.sum_pos_iff.mp hpos
  obtain ⟨s, hs, hterm_pos⟩ := Finset.sum_pos_iff.mp hsum_pos
  split_ifs at hterm_pos with heq
  · exact Finset.mem_image.mpr ⟨(eX, s), Finset.mem_product.mpr ⟨heX, hs⟩, heq⟩
  · omega

/-- Maximum vote count across `candidateSupport`. -/
def maxVoteCount {ι κ : Type*} [DecidableEq κ] (X : Finset ι) (key : ι → κ)
    (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (testKey : κ) (testTraces : Fin 25 → ℤ) : ℕ :=
  (candidateSupport X key traces idx testKey).sup
    (candidateVoteFreq X key traces idx testKey testTraces)

/-- The finite set of candidate values attaining `maxVoteCount` when `0 < maxVoteCount`. -/
def tiedMaximizers {ι κ : Type*} [DecidableEq κ] (X : Finset ι) (key : ι → κ)
    (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (testKey : κ) (testTraces : Fin 25 → ℤ) :
    Finset ℤ :=
  (candidateSupport X key traces idx testKey).filter fun n ↦
    candidateVoteFreq X key traces idx testKey testTraces n =
      maxVoteCount X key traces idx testKey testTraces

/-- **Deterministic sign-matching prediction**: returns `some n` when the test key is present in
$X$, the vote dictionary `freq` is nonzero, and $n$ is the unique candidate achieving maximal vote
count; returns `none` whenever probabilistic fallback or tie-breaking sampling is invoked. -/
noncomputable def deterministicSignMatchingPredict {ι κ : Type*} [DecidableEq κ] (X : Finset ι)
    (key : ι → κ) (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (testKey : κ)
    (testTraces : Fin 25 → ℤ) : Option ℤ :=
  let M := matchedTrainingSet X key testKey
  let mv := maxVoteCount X key traces idx testKey testTraces
  let tied := tiedMaximizers X key traces idx testKey testTraces
  if h : M.Nonempty ∧ 0 < mv ∧ tied.card = 1 then
    some (Finset.card_eq_one.mp h.2.2).choose
  else
    none

/-- Sampling from a nonempty finite set `C` of tied candidates weighted by a prior `P0 : PMF ℤ`
(or uniformly on `C` if `P0` assigns zero mass to `C`). -/
noncomputable def sampleTiedCandidates (P0 : PMF ℤ) (C : Finset ℤ) (hC : C.Nonempty) : PMF ℤ := by
  classical
  exact if hsupp : ∃ c ∈ C, c ∈ P0.support then
    P0.filter (C : Set ℤ) ⟨hsupp.choose, hsupp.choose_spec.1, hsupp.choose_spec.2⟩
  else
    empiricalPMFOf C hC id

/-- Sampling from a singleton candidate set `{n}` always yields `PMF.pure n`. -/
theorem sampleTiedCandidates_singleton (P0 : PMF ℤ) (n : ℤ) :
    sampleTiedCandidates P0 {n} (Finset.singleton_nonempty n) = PMF.pure n := by
  classical
  rw [sampleTiedCandidates]
  split_ifs with hsupp
  · ext m
    simp only [PMF.filter_apply, Finset.coe_singleton, Set.indicator_singleton, PMF.pure_apply]
    by_cases hmn : m = n
    · subst hmn
      have hn_supp : m ∈ P0.support := by
        rcases hsupp with ⟨c, hc, hcs⟩
        rw [Finset.mem_singleton] at hc
        exact hc ▸ hcs
      have hn_ne : P0 m ≠ 0 := fun h0 ↦ ((PMF.apply_eq_zero_iff P0 m).mp h0) hn_supp
      have hn_top : P0 m ≠ ⊤ := PMF.apply_ne_top P0 m
      simp only [↓reduceIte, Pi.single_eq_same, tsum_pi_single]
      exact ENNReal.mul_inv_cancel hn_ne hn_top
    · simp [hmn]
  · ext m
    simp only [empiricalPMFOf, PMF.ofFinset_apply, id_eq, PMF.pure_apply]
    by_cases hmn : m = n
    · subst hmn
      have hfilt : ({m} : Finset ℤ).filter (fun x ↦ x = m) = {m} := by
        ext x; simp
      simp [hfilt]
    · simp [hmn, Ne.symm hmn]

/-- **Full probabilistic sign-matching classifier (Step 0 + Step 1 + Step 2)**:
- If `matchedTrainingSet X key testKey` is empty, sample from Step 0's prior `empiricalTracePMF`.
- Else if `maxVoteCount = 0`, sample from the empirical distribution of $a_p(E_X)$ over the
  matched training curves.
- Else sample from `tiedMaximizers` weighted by Step 0's prior `empiricalTracePMF`. -/
noncomputable def signMatchingPMF {ι κ : Type*} [DecidableEq κ] (X : Finset ι) (hX : X.Nonempty)
    (key : ι → κ) (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (testKey : κ)
    (testTraces : Fin 25 → ℤ) : PMF ℤ :=
  let M := matchedTrainingSet X key testKey
  if hM : M.Nonempty then
    let mv := maxVoteCount X key traces idx testKey testTraces
    if hmv : 0 < mv then
      have htied : (tiedMaximizers X key traces idx testKey testTraces).Nonempty := by
        obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup (candidateSupport X key traces idx testKey)
          (by
            rcases Finset.eq_empty_or_nonempty (candidateSupport X key traces idx testKey) with
              hemp | hne
            · simp [mv, maxVoteCount, hemp] at hmv
            · exact hne)
          (candidateVoteFreq X key traces idx testKey testTraces)
        exact ⟨n, Finset.mem_filter.mpr ⟨hn, hmax.symm⟩⟩
      sampleTiedCandidates (empiricalTracePMF X hX traces idx)
        (tiedMaximizers X key traces idx testKey testTraces) htied
    else
      empiricalTracePMF M hM traces idx
  else
    empiricalTracePMF X hX traces idx

/-- Whenever `deterministicSignMatchingPredict` returns `some n`, `signMatchingPMF` puts unit
probability mass on `n` (`PMF.pure n`). -/
theorem signMatchingPMF_eq_pure_of_deterministic {ι κ : Type*} [DecidableEq κ] (X : Finset ι)
    (hX : X.Nonempty) (key : ι → κ) (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (testKey : κ)
    (testTraces : Fin 25 → ℤ) {n : ℤ}
    (hdet : deterministicSignMatchingPredict X key traces idx testKey testTraces = some n) :
    signMatchingPMF X hX key traces idx testKey testTraces = PMF.pure n := by
  rw [deterministicSignMatchingPredict] at hdet
  split_ifs at hdet with h
  obtain ⟨hM, hmv, hcard⟩ := h
  have hc := (Finset.card_eq_one.mp hcard).choose_spec
  have hchoose_eq : (Finset.card_eq_one.mp hcard).choose = n := Option.some.inj hdet
  rw [← hchoose_eq, signMatchingPMF]
  dsimp only
  split_ifs
  have hset : ∀ (C : Finset ℤ) (hC : C.Nonempty),
      C = {(Finset.card_eq_one.mp hcard).choose} →
        sampleTiedCandidates (empiricalTracePMF X hX traces idx) C hC =
          PMF.pure (Finset.card_eq_one.mp hcard).choose := by
    rintro C hC rfl
    exact sampleTiedCandidates_singleton _ _
  exact hset _ _ hc

/-- **Algorithm 1**: deterministic twist-hash sign-matching
predictor on rational elliptic curves. -/
noncomputable def twistHashDeterministicPredict (X : Finset (WeierstrassCurve ℚ)) (idx : Fin 25)
    (E_T : WeierstrassCurve ℚ) : Option ℤ :=
  deterministicSignMatchingPredict X twistHash traceVector25 idx (twistHash E_T)
    (traceVector25 E_T)

/-- **Algorithm 1**: probabilistic twist-hash sign-matching
classifier on rational elliptic curves. -/
noncomputable def twistHashSignMatchingPMF (X : Finset (WeierstrassCurve ℚ))
    (hX : X.Nonempty) (idx : Fin 25) (E_T : WeierstrassCurve ℚ) : PMF ℤ :=
  signMatchingPMF X hX twistHash traceVector25 idx (twistHash E_T) (traceVector25 E_T)

/-- The $r$-th largest prime below $100$ (indexed from $r = 0 \mapsto 97$ down to
$r = 24 \mapsto 2$). -/
def largestPrimesBelow100 (k : ℕ) (r : Fin k) : ℕ :=
  primesBelow100 ⟨24 - r.1, by omega⟩

/-- The $k$-largest-prime magnitude proxy key $k(E) = (|a_{p_1}(E)|, \dots, |a_{p_k}(E)|)$ used
in Section 3.2, Section 3.3, and Algorithm 2. -/
noncomputable def proxyKey (k : ℕ) (E : WeierstrassCurve ℚ) : Fin k → ℕ :=
  fun r ↦ Int.natAbs (frobeniusTraceAt E (largestPrimesBelow100 k r))

/-- **Algorithm 2**: deterministic $k$-largest-prime proxy
sign-matching predictor on rational elliptic curves. -/
noncomputable def proxyDeterministicPredict (k : ℕ) (X : Finset (WeierstrassCurve ℚ))
    (idx : Fin 25) (E_T : WeierstrassCurve ℚ) : Option ℤ :=
  deterministicSignMatchingPredict X (proxyKey k) traceVector25 idx (proxyKey k E_T)
    (traceVector25 E_T)

/-- **Algorithm 2**: probabilistic $k$-largest-prime proxy
sign-matching classifier on rational elliptic curves. -/
noncomputable def proxySignMatchingPMF (k : ℕ) (X : Finset (WeierstrassCurve ℚ))
    (hX : X.Nonempty) (idx : Fin 25) (E_T : WeierstrassCurve ℚ) : PMF ℤ :=
  signMatchingPMF X hX (proxyKey k) traceVector25 idx (proxyKey k E_T) (traceVector25 E_T)

end KeyedClassifier

/-! ### 3. Worked Section 3.1 Examples -/

section WorkedExamples

/-- Trace vector for Example 1 training curve $E_1 = (-2, 0, \mathbf{4}, -3, 4, -5, 0, \dots)$
with target prime $p = 5$ at index `2 : Fin 25`. -/
def example1Curve1Traces : Fin 25 → ℤ :=
  fun i ↦ match i.1 with
    | 0 => -2
    | 1 => 0
    | 2 => 4
    | 3 => -3
    | 4 => 4
    | 5 => -5
    | _ => 0

/-- Trace vector for Example 1 training curve $E_2 = (2, 1, \mathbf{-4}, 3, 4, 5, 0, \dots)$
with target prime $p = 5$ at index `2 : Fin 25`. -/
def example1Curve2Traces : Fin 25 → ℤ :=
  fun i ↦ match i.1 with
    | 0 => 2
    | 1 => 1
    | 2 => -4
    | 3 => 3
    | 4 => 4
    | 5 => 5
    | _ => 0

/-- **Exact verification of Section 3.1 Example 1 (Steps 1.1–1.4, lines 415–449)**:
at $p = 5$ (`idx = 2`), $\mathrm{sgn}(E_1, E_2)$ has first five coordinates
$(-1, 0, -1, +1, -1)$ and target sign relation $\mathrm{sgn}_5(E_1, E_2) = -1$. -/
theorem section3_example1_verified :
    let idx : Fin 25 := 2
    let pat := relSignPatternOfTuple example1Curve1Traces example1Curve2Traces idx
    (pat 0, pat 1, pat 2, pat 3, pat 4) = (-1, 0, -1, 1, -1) ∧
      targetSignRelationOfTuple example1Curve1Traces example1Curve2Traces idx = -1 := by
  decide

/-- Trace vector for Example 2 test curve $E_T = (2, -1, \mathbf{?}, 5, 6, -3, 0, \dots)$. -/
def example2TestTraces : Fin 25 → ℤ :=
  fun i ↦ match i.1 with
    | 0 => 2
    | 1 => -1
    | 2 => 4
    | 3 => 5
    | 4 => 6
    | 5 => -3
    | _ => 0

/-- Trace vector for Example 2 matched training curve
$E_X = (-2, 1, \mathbf{-4}, -5, 0, 3, 0, \dots)$. -/
def example2TrainTraces : Fin 25 → ℤ :=
  fun i ↦ match i.1 with
    | 0 => -2
    | 1 => 1
    | 2 => -4
    | 3 => -5
    | 4 => 0
    | 5 => 3
    | _ => 0

/-- **Exact verification of Section 3.1 Example 2 (Steps 2.1–2.5, lines 455–498)**:
at $p = 5$ (`idx = 2`), $\mathrm{sgn}(E_T, E_X)$ has first five coordinates
$(-1, -1, -1, 0, -1)$, and for lookup counts $\{-1 : 80, 0 : 20\}$ with $a_5(E_X) = -4$,
the candidate vote frequencies are $\mathrm{freq}[4] = 80 > 20 = \mathrm{freq}[0]$, yielding
$\arg\max_{n \in \mathbb{Z}} \mathrm{freq}[n] = 4$. -/
theorem section3_example2_verified :
    let idx : Fin 25 := 2
    let pat := relSignPatternOfTuple example2TestTraces example2TrainTraces idx
    let a5X := example2TrainTraces idx
    let freq : ℤ → ℕ := fun n ↦
      (if (-1 : ℤ) * a5X = n then 80 else 0) + (if (0 : ℤ) * a5X = n then 20 else 0)
    (pat 0, pat 1, pat 2, pat 3, pat 4) = (-1, -1, -1, 0, -1) ∧
      freq 4 = 80 ∧ freq 0 = 20 ∧ freq 0 < freq 4 ∧
      (∀ n : ℤ, n ≠ 4 → freq n < freq 4) := by
  refine ⟨by decide, by decide, by decide, by decide, fun n hn ↦ ?_⟩
  dsimp only [example2TrainTraces]
  by_cases hn0 : n = 0
  · subst hn0; decide
  · have h1 : (4 : ℤ) ≠ n := hn.symm
    have h2 : (0 : ℤ) ≠ n := Ne.symm hn0
    simp [h1, h2]

end WorkedExamples

/-! ### 4. Quadratic-Twist Sign-Pattern Identity and Exact Trace Recovery -/

section ExactRecovery

/-- **Quadratic twist relative sign identity**: if $W/\mathbb{Z}$ is an integral Weierstrass
curve, $d_1, d_2 \in \mathbb{Z}$, and $p$ is an odd prime not dividing $\Delta(W) d_1 d_2$, then
the target sign relation between $W_{\mathbb{Q}}^{(d_1)}$ and $W_{\mathbb{Q}}^{(d_2)}$ at $p$
satisfies
$$\mathrm{sgn}_p(W_{\mathbb{Q}}^{(d_1)}, W_{\mathbb{Q}}^{(d_2)}) =
  \left(\frac{d_1}{p}\right)\left(\frac{d_2}{p}\right) \mathrm{sgn}(a_p(W_{\mathbb{Q}}))^2.$$ -/
theorem targetSignRelation_quadraticTwistBy_eq (W : WeierstrassCurve ℤ) {d₁ d₂ : ℤ}
    (idx : Fin 25)
    (hp2 : primesBelow100 idx ≠ 2)
    (hΔ : ¬ (primesBelow100 idx : ℤ) ∣ W.Δ)
    (hd₁p : ¬ (primesBelow100 idx : ℤ) ∣ d₁)
    (hd₂p : ¬ (primesBelow100 idx : ℤ) ∣ d₂) :
    have hp : (primesBelow100 idx).Prime := by
      fin_cases idx <;> decide
    have : Fact (primesBelow100 idx).Prime := ⟨hp⟩
    targetSignRelation (quadraticTwistBy (W.baseChange ℚ) d₁)
      (quadraticTwistBy (W.baseChange ℚ) d₂) idx =
      (legendreSym (primesBelow100 idx) d₁ : ℤ) *
        (legendreSym (primesBelow100 idx) d₂ : ℤ) *
        intSign (frobeniusTraceAt (W.baseChange ℚ) (primesBelow100 idx)) ^ 2 := by
  intro hp _
  simp only [targetSignRelation, targetSignRelationOfTuple, traceVector25]
  rw [frobeniusTraceAt_quadraticTwistBy_eq_legendreSym_mul W hp hp2 hΔ hd₁p,
    frobeniusTraceAt_quadraticTwistBy_eq_legendreSym_mul W hp hp2 hΔ hd₂p,
    intSign_mul, intSign_mul]
  have hleg₁ : intSign (legendreSym (primesBelow100 idx) d₁ : ℤ) =
      (legendreSym (primesBelow100 idx) d₁ : ℤ) := by
    have hne : (d₁ : ZMod (primesBelow100 idx)) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hd₁p
    rcases legendreSym.eq_one_or_neg_one (primesBelow100 idx) hne with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hleg₂ : intSign (legendreSym (primesBelow100 idx) d₂ : ℤ) =
      (legendreSym (primesBelow100 idx) d₂ : ℤ) := by
    have hne : (d₂ : ZMod (primesBelow100 idx)) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hd₂p
    rcases legendreSym.eq_one_or_neg_one (primesBelow100 idx) hne with h1 | hm1
    · simp [h1]
    · simp [hm1]
  rw [hleg₁, hleg₂]
  ring

/-- **Exact deterministic trace recovery theorem**: if the test key appears in $X$, at least one
matched training curve $e_X$ has a positive lookup count for some sign $s$, and every matched
training curve $e_X$ and lookup entry `(pat, s)` matching $\mathrm{sgn}(E_T, e_X)$ yields the
true target trace $s \cdot a_p(e_X) = a_p(E_T)$ (as holds in every non-colliding quadratic twist
family), then `deterministicSignMatchingPredict` returns `some (testTraces idx)` and
`signMatchingPMF` equals `PMF.pure (testTraces idx)`. -/
theorem deterministicSignMatchingPredict_eq_some_of_consistent {ι κ : Type*} [DecidableEq κ]
    (X : Finset ι) (key : ι → κ) (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (testKey : κ)
    (testTraces : Fin 25 → ℤ)
    (hex : ∃ eX ∈ matchedTrainingSet X key testKey, ∃ s ∈ signAlphabet,
      0 < signLookupCount X key traces idx (relSignPatternOfTuple testTraces (traces eX) idx) s)
    (hcons : ∀ eX ∈ matchedTrainingSet X key testKey, ∀ s ∈ signAlphabet,
      0 < signLookupCount X key traces idx (relSignPatternOfTuple testTraces (traces eX) idx) s →
      s * traces eX idx = testTraces idx) :
    deterministicSignMatchingPredict X key traces idx testKey testTraces =
      some (testTraces idx) := by
  have hM : (matchedTrainingSet X key testKey).Nonempty := by
    obtain ⟨eX, heX, _⟩ := hex
    exact ⟨eX, heX⟩
  have hpos_target :
      0 < candidateVoteFreq X key traces idx testKey testTraces (testTraces idx) := by
    obtain ⟨eX, heX, s, hs, hcnt⟩ := hex
    rw [candidateVoteFreq]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨eX, heX, ?_⟩
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨s, hs, ?_⟩
    split_ifs with heq
    · exact hcnt
    · exact absurd (hcons eX heX s hs hcnt) heq
  have hzero_other : ∀ n : ℤ, n ≠ testTraces idx →
      candidateVoteFreq X key traces idx testKey testTraces n = 0 := by
    intro n hn
    rw [candidateVoteFreq]
    refine Finset.sum_eq_zero fun eX heX ↦ Finset.sum_eq_zero fun s hs ↦ ?_
    split_ifs with heq
    · by_contra hne0
      exact hn (heq.symm.trans (hcons eX heX s hs (Nat.pos_of_ne_zero hne0)))
    · rfl
  have hsupp_target : testTraces idx ∈ candidateSupport X key traces idx testKey :=
    mem_candidateSupport_of_candidateVoteFreq_pos X key traces idx testKey testTraces hpos_target
  have hmax_eq : maxVoteCount X key traces idx testKey testTraces =
      candidateVoteFreq X key traces idx testKey testTraces (testTraces idx) := by
    apply le_antisymm
    · refine Finset.sup_le fun n _ ↦ ?_
      by_cases hn : n = testTraces idx
      · rw [hn]
      · rw [hzero_other n hn]
        exact Nat.zero_le _
    · exact Finset.le_sup hsupp_target
  have htied_eq : tiedMaximizers X key traces idx testKey testTraces = {testTraces idx} := by
    ext n
    simp only [tiedMaximizers, Finset.mem_filter, Finset.mem_singleton, hmax_eq]
    refine ⟨fun ⟨_, hfreq⟩ ↦ ?_, fun hn ↦ ⟨hn ▸ hsupp_target, hn ▸ rfl⟩⟩
    by_contra hne
    rw [hzero_other n hne] at hfreq
    omega
  rw [deterministicSignMatchingPredict]
  split_ifs with h
  · have hc := (Finset.card_eq_one.mp (by rw [htied_eq, Finset.card_singleton] :
      (tiedMaximizers X key traces idx testKey testTraces).card = 1)).choose_spec
    have hc' : ({testTraces idx} : Finset ℤ) =
        {(Finset.card_eq_one.mp (by rw [htied_eq, Finset.card_singleton] :
          (tiedMaximizers X key traces idx testKey testTraces).card = 1)).choose} :=
      htied_eq.symm.trans hc
    rw [Finset.singleton_inj] at hc'
    exact congrArg some hc'.symm
  · exact absurd ⟨hM, hmax_eq ▸ hpos_target, by rw [htied_eq, Finset.card_singleton]⟩ h

/-- Corollary of `deterministicSignMatchingPredict_eq_some_of_consistent` for the full
probabilistic classifier `signMatchingPMF`. -/
theorem signMatchingPMF_eq_pure_of_consistent {ι κ : Type*} [DecidableEq κ] (X : Finset ι)
    (hX : X.Nonempty) (key : ι → κ) (traces : ι → Fin 25 → ℤ) (idx : Fin 25) (testKey : κ)
    (testTraces : Fin 25 → ℤ)
    (hex : ∃ eX ∈ matchedTrainingSet X key testKey, ∃ s ∈ signAlphabet,
      0 < signLookupCount X key traces idx (relSignPatternOfTuple testTraces (traces eX) idx) s)
    (hcons : ∀ eX ∈ matchedTrainingSet X key testKey, ∀ s ∈ signAlphabet,
      0 < signLookupCount X key traces idx (relSignPatternOfTuple testTraces (traces eX) idx) s →
      s * traces eX idx = testTraces idx) :
    signMatchingPMF X hX key traces idx testKey testTraces = PMF.pure (testTraces idx) :=
  signMatchingPMF_eq_pure_of_deterministic X hX key traces idx testKey testTraces
    (deterministicSignMatchingPredict_eq_some_of_consistent X key traces idx testKey testTraces
      hex hcons)

/-- **Intended-domain instantiation on the genuine rational elliptic curve `11.a2`**:
for a training set containing `E₁₁` (`11.a2`), querying `twistHashDeterministicPredict` on `E₁₁`
at any prime index `idx : Fin 25` with $a_p(E_{11}) \ne 0$ recovers the exact Frobenius trace
$a_p(E_{11})$ deterministically. -/
theorem intended_domain_twistHash_signMatching_recovery (idx : Fin 25)
    (hap_ne : frobeniusTraceAt (TauCeti.WorkedExamples.curve11a2.baseChange ℚ)
      (primesBelow100 idx) ≠ 0) :
    let E₁₁ := TauCeti.WorkedExamples.curve11a2.baseChange ℚ
    let X : Finset (WeierstrassCurve ℚ) := {E₁₁}
    twistHashDeterministicPredict X idx E₁₁ =
      some (frobeniusTraceAt E₁₁ (primesBelow100 idx)) := by
  intro E₁₁ X
  have hmatch : matchedTrainingSet X twistHash (twistHash E₁₁) = {E₁₁} := by
    ext E
    simp only [matchedTrainingSet, X, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hE, _⟩ ↦ hE, fun hE ↦ ⟨hE, hE ▸ rfl⟩⟩
  have hself_rel : targetSignRelationOfTuple (traceVector25 E₁₁) (traceVector25 E₁₁) idx = 1 := by
    simp only [targetSignRelationOfTuple, traceVector25]
    rcases lt_trichotomy (frobeniusTraceAt E₁₁ (primesBelow100 idx)) 0 with hlt | heq | hgt
    · rw [intSign_of_neg hlt]; norm_num
    · exact absurd heq hap_ne
    · rw [intSign_of_pos hgt]; norm_num
  have hcnt_pos : 0 < signLookupCount X twistHash traceVector25 idx
      (relSignPatternOfTuple (traceVector25 E₁₁) (traceVector25 E₁₁) idx) 1 := by
    rw [signLookupCount, Finset.card_pos]
    refine ⟨(E₁₁, E₁₁), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, rfl, rfl, hself_rel⟩⟩
    · simp [X]
    · simp [X]
  refine deterministicSignMatchingPredict_eq_some_of_consistent X twistHash traceVector25 idx
    (twistHash E₁₁) (traceVector25 E₁₁)
    ⟨E₁₁, by rw [hmatch]; exact Finset.mem_singleton_self E₁₁,
      1, by simp [signAlphabet], hcnt_pos⟩
    ?_
  intro eX heX s hs hpos
  rw [hmatch, Finset.mem_singleton] at heX
  subst heX
  rw [signLookupCount, Finset.card_pos] at hpos
  obtain ⟨⟨e₁, e₂⟩, hp_mem⟩ := hpos
  obtain ⟨hp_prod, _, _, hs_rel⟩ := Finset.mem_filter.mp hp_mem
  obtain ⟨he₁, he₂⟩ := Finset.mem_product.mp hp_prod
  simp only [X, Finset.mem_singleton] at he₁ he₂
  subst he₁ he₂
  rw [← hs_rel, hself_rel, one_mul]

end ExactRecovery

/-! ### 5. Parity Invariance Beyond Twist Classes & `ECQ7` Twist-Hash Deduplication -/

section BeyondTwistClasses

/-- **Quadratic-twist parity invariance (Section 4.1)**: for any integral Weierstrass curve
$W/\mathbb{Z}$, integer $d \in \mathbb{Z}$, and odd prime $p \nmid \Delta(W) d$, the parity
$a_p(W_{\mathbb{Q}}^{(d)}) \bmod 2$ coincides with $a_p(W_{\mathbb{Q}}) \bmod 2$. -/
theorem frobeniusTraceAt_quadraticTwistBy_mod_two (W : WeierstrassCurve ℤ) {d : ℤ}
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp2 : p ≠ 2)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hdp : ¬ (p : ℤ) ∣ d) :
    frobeniusTraceAt (quadraticTwistBy (W.baseChange ℚ) d) p % 2 =
      frobeniusTraceAt (W.baseChange ℚ) p % 2 := by
  rw [frobeniusTraceAt_quadraticTwistBy_eq_legendreSym_mul W hp hp2 hΔ hdp]
  have hd_mod_ne : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdp
  rcases legendreSym.eq_one_or_neg_one p hd_mod_ne with h1 | hm1
  · rw [h1, one_mul]
  · rw [hm1, neg_one_mul]
    omega

/-- Auxiliary accumulator keeping the first representative of each twist hash in a list. -/
noncomputable def dedupByTwistHashAux :
    List (WeierstrassCurve ℚ) → Finset (ZMod twistHashModulus) → List (WeierstrassCurve ℚ)
  | [], _ => []
  | E :: rest, seen =>
      if twistHash E ∈ seen then
        dedupByTwistHashAux rest seen
      else
        E :: dedupByTwistHashAux rest (insert (twistHash E) seen)

/-- **Conductor-ordered twist-hash deduplication (`ECQ7`, Section 4.2)**: keeping the first
representative of each twist hash $h(E)$ from an ascending conductor-ordered sequence of elliptic
curves. -/
noncomputable def dedupByTwistHash (L : List (WeierstrassCurve ℚ)) : List (WeierstrassCurve ℚ) :=
  dedupByTwistHashAux L ∅

private lemma mem_dedupByTwistHashAux_iff {L : List (WeierstrassCurve ℚ)}
    {seen : Finset (ZMod twistHashModulus)} {E : WeierstrassCurve ℚ} :
    E ∈ dedupByTwistHashAux L seen → E ∈ L ∧ twistHash E ∉ seen := by
  induction L generalizing seen with
  | nil => simp [dedupByTwistHashAux]
  | cons E₀ rest ih =>
    simp only [dedupByTwistHashAux]
    split_ifs with hseen
    · intro hmem
      obtain ⟨hrest, hnot⟩ := ih hmem
      exact ⟨List.mem_cons_of_mem E₀ hrest, hnot⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact ⟨List.mem_cons_self .., hseen⟩
      · obtain ⟨hrest', hnot⟩ := ih hrest
        exact ⟨List.mem_cons_of_mem E₀ hrest', fun h0 ↦ hnot (Finset.mem_insert_of_mem h0)⟩

private lemma mem_map_twistHash_dedupByTwistHashAux_iff {L : List (WeierstrassCurve ℚ)}
    {seen : Finset (ZMod twistHashModulus)} {h : ZMod twistHashModulus} :
    h ∈ (dedupByTwistHashAux L seen).map twistHash ↔
      h ∈ L.map twistHash ∧ h ∉ seen := by
  induction L generalizing seen with
  | nil => simp [dedupByTwistHashAux]
  | cons E₀ rest ih =>
    simp only [dedupByTwistHashAux, List.map_cons, List.mem_cons]
    split_ifs with hseen
    · rw [ih]
      refine ⟨fun ⟨hh, hnot⟩ ↦ ⟨Or.inr hh, hnot⟩, ?_⟩
      rintro ⟨rfl | hh, hnot⟩
      · exact absurd hseen hnot
      · exact ⟨hh, hnot⟩
    · simp only [List.map_cons, List.mem_cons, ih, Finset.mem_insert, not_or]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨hh, hne, hnot⟩)
        · exact ⟨Or.inl rfl, hseen⟩
        · exact ⟨Or.inr hh, hnot⟩
      · rintro ⟨rfl | hh, hnot⟩
        · exact Or.inl rfl
        · by_cases heq : h = twistHash E₀
          · exact Or.inl heq
          · exact Or.inr ⟨hh, heq, hnot⟩

private lemma nodup_map_twistHash_dedupByTwistHashAux {L : List (WeierstrassCurve ℚ)}
    {seen : Finset (ZMod twistHashModulus)} :
    ((dedupByTwistHashAux L seen).map twistHash).Nodup := by
  induction L generalizing seen with
  | nil => simp [dedupByTwistHashAux]
  | cons E₀ rest ih =>
    simp only [dedupByTwistHashAux]
    split_ifs with hseen
    · exact ih
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih⟩
      obtain ⟨_, hnot⟩ := mem_map_twistHash_dedupByTwistHashAux_iff.mp hmem
      exact hnot (Finset.mem_insert_self _ _)

/-- **Uniqueness of twist-hash representatives**: `dedupByTwistHash L` contains at most one curve
for every twist hash $h(E)$. -/
theorem nodup_map_twistHash_dedupByTwistHash (L : List (WeierstrassCurve ℚ)) :
    ((dedupByTwistHash L).map twistHash).Nodup :=
  nodup_map_twistHash_dedupByTwistHashAux

/-- **Completeness of twist-hash representatives**: every twist hash appearing in `L` is
represented in `dedupByTwistHash L`. -/
theorem mem_map_twistHash_dedupByTwistHash_iff (L : List (WeierstrassCurve ℚ))
    (h : ZMod twistHashModulus) :
    h ∈ (dedupByTwistHash L).map twistHash ↔ h ∈ L.map twistHash := by
  simp [dedupByTwistHash, mem_map_twistHash_dedupByTwistHashAux_iff]

/-- Every element of `dedupByTwistHash L` belongs to `L`. -/
theorem mem_of_mem_dedupByTwistHash {L : List (WeierstrassCurve ℚ)} {E : WeierstrassCurve ℚ}
    (hE : E ∈ dedupByTwistHash L) : E ∈ L :=
  (mem_dedupByTwistHashAux_iff hE).1

private lemma dedupByTwistHashAux_first_le {L : List (WeierstrassCurve ℚ)}
    (hsort : L.Pairwise fun (E₁ E₂ : WeierstrassCurve ℚ) ↦
      ∀ [E₁.IsElliptic] [E₂.IsElliptic], curveConductorNorm E₁ ≤ curveConductorNorm E₂)
    {seen : Finset (ZMod twistHashModulus)} {E₀ E : WeierstrassCurve ℚ}
    (hE₀ : E₀ ∈ dedupByTwistHashAux L seen) (hE : E ∈ L)
    (hh : twistHash E = twistHash E₀) [E₀.IsElliptic] [E.IsElliptic] :
    curveConductorNorm E₀ ≤ curveConductorNorm E := by
  induction L generalizing seen with
  | nil => simp at hE
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    simp only [dedupByTwistHashAux] at hE₀
    split_ifs at hE₀ with hseen
    · rcases List.mem_cons.mp hE with rfl | hrest
      · obtain ⟨_, hnot⟩ := mem_dedupByTwistHashAux_iff hE₀
        exact absurd (hh ▸ hseen) hnot
      · exact ih hsort.2 hE₀ hrest
    · rcases List.mem_cons.mp hE₀ with rfl | hrest₀
      · rcases List.mem_cons.mp hE with rfl | hrest
        · exact le_rfl
        · exact hsort.1 E hrest
      · rcases List.mem_cons.mp hE with rfl | hrest
        · obtain ⟨_, hnot⟩ := mem_dedupByTwistHashAux_iff hrest₀
          exact absurd (Finset.mem_insert_self _ _) (hh ▸ hnot)
        · exact ih hsort.2 hrest₀ hrest

/-- **Minimal-conductor representative property (`ECQ7`, Section 4.2)**: if `L` is ordered in
ascending order of conductor $N(E)$, then every curve `E₀ ∈ dedupByTwistHash L` has minimal
conductor among all curves `E ∈ L` sharing the same twist hash. -/
theorem curveConductorNorm_le_of_mem_dedupByTwistHash {L : List (WeierstrassCurve ℚ)}
    (hsort : L.Pairwise fun (E₁ E₂ : WeierstrassCurve ℚ) ↦
      ∀ [E₁.IsElliptic] [E₂.IsElliptic], curveConductorNorm E₁ ≤ curveConductorNorm E₂)
    {E₀ E : WeierstrassCurve ℚ} (hE₀ : E₀ ∈ dedupByTwistHash L) (hE : E ∈ L)
    (hh : twistHash E = twistHash E₀) [E₀.IsElliptic] [E.IsElliptic] :
    curveConductorNorm E₀ ≤ curveConductorNorm E :=
  dedupByTwistHashAux_first_le hsort hE₀ hE hh

end BeyondTwistClasses

end Papers.arxiv_2605_14288
