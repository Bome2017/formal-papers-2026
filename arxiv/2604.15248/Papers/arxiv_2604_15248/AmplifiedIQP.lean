module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Buzet, André Chailloux, "IQP
   circuits for 2-Forrelation", arXiv:2604.15248, https://arxiv.org/abs/2604.15248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Iteration
public import Papers.arxiv_2604_15248.ForrelationIQP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.Concentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplified Non-Adaptive `(BPP^IQP)^O` Algorithm for 2-Forrelation

This module formalizes the `(BPP^IQP)^O` upper bound and non-adaptivity property used in Section
4.2 of Buzet and Chailloux, *"IQP circuits for 2-Forrelation"* (`arXiv:2604.15248`,
`iqpmain3.tex:204-212`):

- **2-Forrelation promise and language**: `SatisfiesForrelationPromise` and `forrelationLanguage`
  on unary inputs `1ⁿ` (`n ≥ 23`), separating `Φ² ≥ 1 / (2304 n²)` (YES) from
  `Φ² ≤ 1 / (9216 n²)` (NO). Unused empty oracle lengths automatically satisfy the NO promise since
  `Φ(false, false)² = 2⁻ⁿ ≤ 1 / (9216 n²)` for all `n ≥ 23`.
- **Strict oracle PPT certification**: `forrelationAmpProgram` repeats the prefix-bounded two-query
  IQP test `forrelationReps n = O(n⁴)` times independently and applies a threshold check; it is
  certified as `IsOraclePPTOn encBits encBool forrelationAmpProgram`.
- **Hoeffding amplification**: `forrelationLanguage_mem_BPPWithIQPOracle` proves that for every
  oracle `O` satisfying `SatisfiesForrelationPromise O`, `forrelationAmpProgram` decides
  `forrelationLanguage O` with two-sided error at most `1/3`, placing
  `forrelationLanguage O ∈ BPPWithIQPOracle O encBits`.
- **Remark 1** (`iqpmain3.tex:210-212`): `remark_nonadaptive_forrelationAmpProgram` proves that
  the distribution of the query sequence sent by `forrelationAmpProgram` to `iqpOracle` is
  completely independent of the oracle responses and has deterministic length
  `2 * forrelationReps n` on valid inputs `1ⁿ` (`n ≥ 23`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_15248

open Finset Cslib Cslib.BitString Cslib.Probability
open Turing Turing.MultiTapeTM
open scoped BigOperators

/-! ## Empty-Length 2-Forrelation and the Promise Language -/

/-- The 2-Forrelation of the constant `false` pair `(f, g) = (0, 0)` (all-`+1` signs) equals
`1 / √(2^n)`. -/
theorem forrelation_const_false (n : ℕ) :
    forrelation (fun _ : BitString n ↦ false) (fun _ : BitString n ↦ false) =
      (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
  rw [forrelation_eq_forrelationReal, forrelationReal_eq_sum]
  simp only [signVal, Bool.false_eq_true, ↓reduceIte, mul_one]
  have hsum : ∑ x : BitString n, ∑ y : BitString n, dotSign ℝ x y = (2 : ℝ) ^ n := by
    simp_rw [sum_dotSign ℝ]
    simp
  rw [hsum]
  have h3 : (2 : ℝ) ^ (3 * n) = ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ n := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_inv]
  have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- The squared 2-Forrelation of the constant `false` pair equals `2⁻ⁿ`. -/
theorem forrelation_const_false_sq (n : ℕ) :
    forrelation (fun _ : BitString n ↦ false) (fun _ : BitString n ↦ false) ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ := by
  rw [forrelation_const_false, inv_pow, Real.sq_sqrt (by positivity)]

private lemma nineTwoOneSix_mul_sq_le_two_pow {n : ℕ} (hn : 23 ≤ n) :
    9216 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc 9216 * (k + 1) ^ 2 ≤ 9216 * (2 * k ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = 2 * (9216 * k ^ 2) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- For all `n ≥ 23`, the constant `false` pair has squared 2-Forrelation at most
`1 / (9216 n²)`. -/
theorem forrelation_const_false_sq_le {n : ℕ} (hn : 23 ≤ n) :
    forrelation (fun _ : BitString n ↦ false) (fun _ : BitString n ↦ false) ^ 2 ≤
      (9216 * (n : ℝ) ^ 2)⁻¹ := by
  rw [forrelation_const_false_sq]
  have hpos : (0 : ℝ) < 9216 * (n : ℝ) ^ 2 := by positivity
  have hle : (9216 * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast nineTwoOneSix_mul_sq_le_two_pow hn
  exact inv_anti₀ hpos hle

/-- If an oracle `O` contains no words of length `n + 1`, then `oraclePairAt O n` is the constant
`false` pair. -/
theorem oraclePairAt_eq_const_false_of_no_words {O : Set (List Bool)} {n : ℕ}
    (h : ∀ w ∈ O, w.length ≠ n + 1) :
    oraclePairAt O n = (fun _ ↦ false, fun _ ↦ false) := by
  classical
  ext x
  · rw [oraclePairAt_fst, decide_eq_false_iff_not]
    intro hmem
    exact h _ hmem (by simp)
  · rw [oraclePairAt_snd, decide_eq_false_iff_not]
    intro hmem
    exact h _ hmem (by simp)

/-- An oracle `O : Set (List Bool)` satisfies the 2-Forrelation promise if at every length
`n ≥ 23`, the encoded pair `(f, g) = oraclePairAt O n` satisfies either
`Φ(f, g)² ≥ 1 / (2304 n²)` (YES) or `Φ(f, g)² ≤ 1 / (9216 n²)` (NO). -/
@[expose]
def SatisfiesForrelationPromise (O : Set (List Bool)) : Prop :=
  ∀ n : ℕ, 23 ≤ n →
    (2304 * (n : ℝ) ^ 2)⁻¹ ≤ forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 ∨
    forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 ≤ (9216 * (n : ℝ) ^ 2)⁻¹

/-- The empty oracle satisfies `SatisfiesForrelationPromise` (non-vacuity witness). -/
theorem satisfiesForrelationPromise_empty : SatisfiesForrelationPromise ∅ := by
  intro n hn
  right
  rw [oraclePairAt_eq_const_false_of_no_words (fun _ hw ↦ False.elim hw)]
  exact forrelation_const_false_sq_le hn

/-- The unary 2-Forrelation language relative to an oracle `O`: strings `1ⁿ` with `n ≥ 23`
whose oracle pair `(f, g) = oraclePairAt O n` satisfies `Φ(f, g)² ≥ 1 / (2304 n²)`. -/
@[expose]
def forrelationLanguage (O : Set (List Bool)) : Set (List Bool) :=
  {w | w.all id = true ∧ 23 ≤ w.length ∧
    (2304 * (w.length : ℝ) ^ 2)⁻¹ ≤
      forrelation (oraclePairAt O w.length).1 (oraclePairAt O w.length).2 ^ 2}

theorem replicate_mem_forrelationLanguage_iff (O : Set (List Bool)) {n : ℕ} (hn : 23 ≤ n) :
    List.replicate n true ∈ forrelationLanguage O ↔
      (2304 * (n : ℝ) ^ 2)⁻¹ ≤ forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 := by
  dsimp only [forrelationLanguage, Set.mem_ofPred_eq]
  rw [List.length_replicate]
  simp [hn]

/-! ## Amplified Non-Adaptive `(BPP^IQP)^O` Algorithm -/

/-- Constant factor `3 · 73728²` in the `O(n⁴)` repetition schedule, giving Hoeffding error at most
`2 · exp(-6) ≤ 2/7 < 1/3`. -/
@[expose]
def forrelationRepConst : ℕ := 3 * 73728 ^ 2

/-- Number of independent repetitions of the two-query IQP test on input length `n`:
`forrelationRepConst * n ^ 4 = O(n⁴)`. -/
@[expose]
def forrelationReps (n : ℕ) : ℕ := forrelationRepConst * n ^ 4

/-- Prefix-bounded version of `forrelationSingleQueryComp` using `List.take (n + 2)` on the IQP
oracle reply so that it satisfies the strict oracle PPT interface `IsOraclePPTOn`. Since every
queried circuit has at most `n + 2` qubits, the distribution against `iqpOracle O` is identical to
`forrelationSingleQueryComp n`. -/
@[expose]
noncomputable def forrelationSingleQueryCompTake (n : ℕ) : WordOracleComp Unit Bool := do
  let coin ← ProbOracleComp.sample (ProbComp.uniform Bool)
  if n % 2 == 1 then
    if !coin then
      let y ← List.take (n + 2) <$>
        ProbOracleComp.query ((), encIQPCircuitDesc (oddCircuitDesc n))
      pure (oddAcceptBool n y)
    else
      let y ← List.take (n + 2) <$>
        ProbOracleComp.query ((), encIQPCircuitDesc (evenCircuitDesc n))
      pure (evenAcceptBool n y)
  else
    if !coin then
      let y ← List.take (n + 2) <$>
        ProbOracleComp.query ((), encIQPCircuitDesc (oddCircuitDescPad n))
      pure (oddAcceptBool (n + 1) y)
    else
      let y ← List.take (n + 2) <$>
        ProbOracleComp.query ((), encIQPCircuitDesc (evenCircuitDescPad n))
      pure (evenAcceptBool (n + 1) y)

/-- Prefix-bounded two-query IQP computation matching `forrelationTwoQueryComp`. -/
@[expose]
noncomputable def forrelationTwoQueryCompTake (n : ℕ) : WordOracleComp Unit Bool := do
  let b₁ ← forrelationSingleQueryCompTake n
  let b₂ ← forrelationSingleQueryCompTake n
  pure (b₁ == b₂)

/-- One repetition step incrementing a unary acceptance counter by the outcome of
`forrelationTwoQueryCompTake n`. -/
@[expose]
noncomputable def forrelationAmpStep (n : ℕ) (acc : ℕ) : WordOracleComp Unit ℕ :=
  (fun b ↦ acc + b.toNat) <$> forrelationTwoQueryCompTake n

/-- Integer threshold test checking `count / forrelationReps n ≥ 1/2 + 3 / (73728 n²)`. -/
@[expose]
def forrelationAmpTest (n count : ℕ) : Bool :=
  decide ((36864 * n ^ 2 + 3) * forrelationReps n ≤ 73728 * n ^ 2 * count)

/-- Amplified non-adaptive `(BPP^IQP)^O` algorithm for `forrelationLanguage O`: validates that
`w = 1ⁿ` with `n ≥ 23`, runs `forrelationReps n = O(n⁴)` independent copies of
`forrelationTwoQueryCompTake n`, and accepts iff the empirical acceptance fraction exceeds
`1/2 + 3 / (73728 n²)`. -/
@[expose]
noncomputable def forrelationAmpProgram (w : List Bool) : WordOracleComp Unit Bool :=
  if w.all id && decide (23 ≤ w.length) then
    let n := w.length
    (fun count ↦ forrelationAmpTest n count) <$>
      OracleComp.iterate (forrelationReps n) (forrelationAmpStep n) 0
  else
    pure false

/-! ### Polynomial-Time Certification (`IsOraclePPTOn`) -/

private lemma computableInPolyTime_cz :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ IQPGate.cz p.1 p.2)
      (encPair encUnary encUnary) encIQPGate := by
  let f : ℕ × ℕ → (Bool × Bool) × (List ℕ × (ℕ × ℕ)) :=
    fun p ↦ ((false, true), ([], (p.1, p.2)))
  have hf : ComputableInPolyTime f (encPair encUnary encUnary)
      (encPair (encPair encBool encBool)
        (encPair (encList encUnary) (encPair encUnary encUnary))) := by
    refine ComputableInPolyTime.prod (ComputableInPolyTime.const (false, true)) ?_
    exact ComputableInPolyTime.prod (ComputableInPolyTime.const []) ComputableInPolyTime.id'
  exact hf.of_enc_eq fun p ↦ by
    simp only [encIQPGate_cz, f]

private lemma computableInPolyTime_oracleQueryRange :
    ComputableInPolyTime (fun n : ℕ ↦ IQPGate.oracleQuery (List.range (n + 1)))
      encUnary encIQPGate := by
  let f : ℕ → (Bool × Bool) × (List ℕ × (ℕ × ℕ)) :=
    fun n ↦ ((true, true), (List.range (n + 1), (0, 0)))
  have hrange : ComputableInPolyTime (fun n : ℕ ↦ List.range (n + 1)) encUnary
      (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
  have hf : ComputableInPolyTime f encUnary
      (encPair (encPair encBool encBool)
        (encPair (encList encUnary) (encPair encUnary encUnary))) :=
    ComputableInPolyTime.prod (ComputableInPolyTime.const (true, true))
      (ComputableInPolyTime.prod hrange (ComputableInPolyTime.const (0, 0)))
  exact hf.of_enc_eq fun n ↦ by
    simp only [encIQPGate_oracleQuery, f]

private lemma computableInPolyTime_quadCZGates :
    ComputableInPolyTime quadCZGates encUnary (encList encIQPGate) := by
  change ComputableInPolyTime (fun n ↦ quadCZGates n) encUnary (encList encIQPGate)
  simp_rw [quadCZGates_eq]
  refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.1).filter fun j ↦ decide (p.2 < j))
      (encPair encUnary encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (by simpa only [Function.comp_def] using
        ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)) ?_
    simpa only [Function.comp_def] using
      ComputableInPolyTime.unary_lt.comp
        (ComputableInPolyTime.prod
          ((ComputableInPolyTime.snd encUnary encUnary).comp
            (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary))
          (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hq12 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    simpa only [Function.comp_def] using
      (ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
  have hi1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 + 1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hq12 (ComputableInPolyTime.const 1)
  have hj1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2 + 1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary)
      (ComputableInPolyTime.const 1)
  simpa only [Function.comp_def] using
    computableInPolyTime_cz.comp (ComputableInPolyTime.prod hi1 hj1)

private lemma computableInPolyTime_weightCZGates :
    ComputableInPolyTime weightCZGates encUnary (encList encIQPGate) := by
  change ComputableInPolyTime (fun n ↦ weightCZGates n) encUnary (encList encIQPGate)
  simp_rw [weightCZGates_eq]
  refine ComputableInPolyTime.mapWithInput ComputableInPolyTime.range ?_
  have hi1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2 + 1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.snd encUnary encUnary) (ComputableInPolyTime.const 1)
  simpa only [Function.comp_def] using
    computableInPolyTime_cz.comp
      (ComputableInPolyTime.prod (ComputableInPolyTime.const 0) hi1)

private lemma computableInPolyTime_encCircuitDesc_of {d : ℕ → IQPCircuitDesc}
    (hq : ComputableInPolyTime (fun n ↦ (d n).qubits) encUnary encUnary)
    (hg : ComputableInPolyTime (fun n ↦ (d n).gates) encUnary (encList encIQPGate)) :
    ComputableInPolyTime (fun n ↦ encIQPCircuitDesc (d n)) encUnary encBits := by
  have hd : ComputableInPolyTime d encUnary encIQPCircuitDesc :=
    (ComputableInPolyTime.prod hq hg).of_enc_eq fun n ↦ by
      simp only [encIQPCircuitDesc_apply]
  exact hd.of_enc_eq fun n ↦ by
    simp only [encBits, Function.Embedding.refl_apply]

private lemma computableInPolyTime_encOddCircuitDesc :
    ComputableInPolyTime (fun n ↦ encIQPCircuitDesc (oddCircuitDesc n)) encUnary encBits := by
  refine computableInPolyTime_encCircuitDesc_of
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)) ?_
  simpa only [oddCircuitDesc_gates, Function.comp_def] using
    (ComputableInPolyTime.cons encIQPGate).comp
      (ComputableInPolyTime.prod computableInPolyTime_oracleQueryRange
        computableInPolyTime_quadCZGates)

private lemma computableInPolyTime_encEvenCircuitDesc :
    ComputableInPolyTime (fun n ↦ encIQPCircuitDesc (evenCircuitDesc n)) encUnary encBits := by
  refine computableInPolyTime_encCircuitDesc_of
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)) ?_
  have happ : ComputableInPolyTime (fun n ↦ quadCZGates n ++ weightCZGates n)
      encUnary (encList encIQPGate) := by
    simpa only [Function.comp_def] using
      (ComputableInPolyTime.listAppend encIQPGate).comp
        (ComputableInPolyTime.prod computableInPolyTime_quadCZGates
          computableInPolyTime_weightCZGates)
  simpa only [evenCircuitDesc_gates, Function.comp_def] using
    (ComputableInPolyTime.cons encIQPGate).comp
      (ComputableInPolyTime.prod computableInPolyTime_oracleQueryRange happ)

private lemma computableInPolyTime_encOddCircuitDescPad :
    ComputableInPolyTime (fun n ↦ encIQPCircuitDesc (oddCircuitDescPad n)) encUnary encBits := by
  have hsucc : ComputableInPolyTime (fun n : ℕ ↦ n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hquad : ComputableInPolyTime (fun n ↦ quadCZGates (n + 1))
      encUnary (encList encIQPGate) := by
    simpa only [Function.comp_def] using computableInPolyTime_quadCZGates.comp hsucc
  refine computableInPolyTime_encCircuitDesc_of
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 2)) ?_
  simpa only [oddCircuitDescPad_gates, Function.comp_def] using
    (ComputableInPolyTime.cons encIQPGate).comp
      (ComputableInPolyTime.prod computableInPolyTime_oracleQueryRange hquad)

private lemma computableInPolyTime_encEvenCircuitDescPad :
    ComputableInPolyTime (fun n ↦ encIQPCircuitDesc (evenCircuitDescPad n)) encUnary encBits := by
  have hsucc : ComputableInPolyTime (fun n : ℕ ↦ n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hquad : ComputableInPolyTime (fun n ↦ quadCZGates (n + 1))
      encUnary (encList encIQPGate) := by
    simpa only [Function.comp_def] using computableInPolyTime_quadCZGates.comp hsucc
  have hweight : ComputableInPolyTime (fun n ↦ weightCZGates (n + 1))
      encUnary (encList encIQPGate) := by
    simpa only [Function.comp_def] using computableInPolyTime_weightCZGates.comp hsucc
  refine computableInPolyTime_encCircuitDesc_of
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 2)) ?_
  have happ : ComputableInPolyTime (fun n ↦ quadCZGates (n + 1) ++ weightCZGates (n + 1))
      encUnary (encList encIQPGate) := by
    simpa only [Function.comp_def] using
      (ComputableInPolyTime.listAppend encIQPGate).comp
        (ComputableInPolyTime.prod hquad hweight)
  simpa only [evenCircuitDescPad_gates, Function.comp_def] using
    (ComputableInPolyTime.cons encIQPGate).comp
      (ComputableInPolyTime.prod computableInPolyTime_oracleQueryRange happ)

private lemma computableInPolyTime_acceptBool (r₁ r₂ : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool ↦
        let b := p.2.headD false
        let w := p.2.tail.count true
        let r := (p.1 + 6 * w) % 8
        let inT := (r == r₁) || (r == r₂)
        if !b then inT else !inT)
      (encPair encUnary encBits) encBool := by
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2.headD false)
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.bitsHeadDWithInput
      (ComputableInPolyTime.snd encUnary encBits) (ComputableInPolyTime.const false)
  have htail : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2.tail)
      (encPair encUnary encBits) encBits := by
    have hdrop := ComputableInPolyTime.bitsDropWithInput
      (ComputableInPolyTime.snd encUnary encBits) (ComputableInPolyTime.const 1)
    exact hdrop.of_enc_eq fun p ↦ by simp [List.drop_one]
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2.tail.count true)
      (encPair encUnary encBits) encUnary := by
    have hcnt := ComputableInPolyTime.countPWith (encA := encBool) (encL := encBits)
      (test := fun q : Unit × Bool ↦ q.2)
      (ComputableInPolyTime.snd encUnit encBool)
      (ComputableInPolyTime.const ()) htail
    exact hcnt.of_enc_eq fun p ↦ by
      congr 1
  have hr : ComputableInPolyTime (fun p : ℕ × List Bool ↦ (p.1 + 6 * p.2.tail.count true) % 8)
      (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_mod.comp
      (ComputableInPolyTime.prod
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.fst encUnary encBits)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) hw))
        (ComputableInPolyTime.const 8))
  have hinT : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦
        ((p.1 + 6 * p.2.tail.count true) % 8 == r₁) ||
          ((p.1 + 6 * p.2.tail.count true) % 8 == r₂))
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const r₁))
      (ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const r₂))
  have hnotb : ComputableInPolyTime (fun p : ℕ × List Bool ↦ !p.2.headD false)
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.bool_not.comp hb
  have hnotinT : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦
        !(((p.1 + 6 * p.2.tail.count true) % 8 == r₁) ||
          ((p.1 + 6 * p.2.tail.count true) % 8 == r₂)))
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.bool_not.comp hinT
  exact hnotb.ite' hinT hnotinT

private lemma computableInPolyTime_oddAcceptBool :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ oddAcceptBool p.1 p.2)
      (encPair encUnary encBits) encBool :=
  computableInPolyTime_acceptBool 1 3

private lemma computableInPolyTime_evenAcceptBool :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ evenAcceptBool p.1 p.2)
      (encPair encUnary encBits) encBool :=
  computableInPolyTime_acceptBool 1 7

/-- `forrelationSingleQueryCompTake` is a strict oracle PPT program. -/
theorem isOraclePPTOn_forrelationSingleQueryCompTake :
    IsOraclePPTOn encUnary encBool forrelationSingleQueryCompTake := by
  unfold forrelationSingleQueryCompTake
  refine (isPPTOn_uniform_bool encUnary).isOraclePPTOn.bind_with ?_
  have hmod : ComputableInPolyTime (fun p : ℕ × Bool ↦ p.1 % 2 == 1)
      (encPair encUnary encBool) encBool :=
    ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_mod.comp
        (ComputableInPolyTime.prod
          (ComputableInPolyTime.fst encUnary encBool) (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 1)
  have hnotc : ComputableInPolyTime (fun p : ℕ × Bool ↦ !p.2)
      (encPair encUnary encBool) encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encUnary encBool)
  have hlim : ComputableInPolyTime (fun p : ℕ × Bool ↦ p.1 + 2)
      (encPair encUnary encBool) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.fst encUnary encBool) (ComputableInPolyTime.const 2)
  have hfst : ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool ↦ (p.1.1, p.2))
      (encPair (encPair encUnary encBool) encBits) (encPair encUnary encBits) :=
    ComputableInPolyTime.prod
      ((ComputableInPolyTime.fst encUnary encBool).comp
        (ComputableInPolyTime.fst (encPair encUnary encBool) encBits))
      (ComputableInPolyTime.snd (encPair encUnary encBool) encBits)
  have hfst_succ : ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool ↦ (p.1.1 + 1, p.2))
      (encPair (encPair encUnary encBool) encBits) (encPair encUnary encBits) :=
    ComputableInPolyTime.prod
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.fst encUnary encBool).comp
          (ComputableInPolyTime.fst (encPair encUnary encBool) encBits))
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.snd (encPair encUnary encBool) encBits)
  refine IsOraclePPTOn.cond hmod (IsOraclePPTOn.cond hnotc ?_ ?_) (IsOraclePPTOn.cond hnotc ?_ ?_)
  · have hq := IsOraclePPTOn.query_take ()
      (computableInPolyTime_encOddCircuitDesc.comp (ComputableInPolyTime.fst encUnary encBool)) hlim
    simpa only [bind_pure_comp, Function.comp_apply] using
      hq.map_with (computableInPolyTime_oddAcceptBool.comp hfst)
  · have hq := IsOraclePPTOn.query_take ()
      (computableInPolyTime_encEvenCircuitDesc.comp (ComputableInPolyTime.fst encUnary encBool))
      hlim
    simpa only [bind_pure_comp, Function.comp_apply] using
      hq.map_with (computableInPolyTime_evenAcceptBool.comp hfst)
  · have hq := IsOraclePPTOn.query_take ()
      (computableInPolyTime_encOddCircuitDescPad.comp (ComputableInPolyTime.fst encUnary encBool))
      hlim
    simpa only [bind_pure_comp, Function.comp_apply] using
      hq.map_with (computableInPolyTime_oddAcceptBool.comp hfst_succ)
  · have hq := IsOraclePPTOn.query_take ()
      (computableInPolyTime_encEvenCircuitDescPad.comp (ComputableInPolyTime.fst encUnary encBool))
      hlim
    simpa only [bind_pure_comp, Function.comp_apply] using
      hq.map_with (computableInPolyTime_evenAcceptBool.comp hfst_succ)

/-- `forrelationTwoQueryCompTake` is a strict oracle PPT program. -/
theorem isOraclePPTOn_forrelationTwoQueryCompTake :
    IsOraclePPTOn encUnary encBool forrelationTwoQueryCompTake := by
  unfold forrelationTwoQueryCompTake
  refine isOraclePPTOn_forrelationSingleQueryCompTake.bind_with ?_
  have h2 : IsOraclePPTOn (encPair encUnary encBool) encBool
      (fun p : ℕ × Bool ↦ forrelationSingleQueryCompTake p.1) :=
    isOraclePPTOn_forrelationSingleQueryCompTake.preprocess
      (ComputableInPolyTime.fst encUnary encBool)
  have heq : ComputableInPolyTime (fun q : (ℕ × Bool) × Bool ↦ q.1.2 == q.2)
      (encPair (encPair encUnary encBool) encBool) encBool :=
    ComputableInPolyTime.beq
      ((ComputableInPolyTime.snd encUnary encBool).comp
        (ComputableInPolyTime.fst (encPair encUnary encBool) encBool))
      (ComputableInPolyTime.snd (encPair encUnary encBool) encBool)
  simpa only [bind_pure_comp] using h2.map_with heq

private lemma computableInPolyTime_forrelationReps :
    ComputableInPolyTime forrelationReps encUnary encUnary :=
  ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const forrelationRepConst) (ComputableInPolyTime.unary_pow 4)

private lemma computableInPolyTime_forrelationAmpTest :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ forrelationAmpTest p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  unfold forrelationAmpTest
  have hn2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 ^ 2)
      (encPair encUnary encUnary) encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp (ComputableInPolyTime.fst encUnary encUnary)
  have hlhs : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (36864 * p.1 ^ 2 + 3) * forrelationReps p.1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 36864) hn2)
        (ComputableInPolyTime.const 3))
      (computableInPolyTime_forrelationReps.comp (ComputableInPolyTime.fst encUnary encUnary))
  have hrhs : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 73728 * p.1 ^ 2 * p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 73728) hn2)
      (ComputableInPolyTime.snd encUnary encUnary)
  exact ComputableInPolyTime.unary_le.comp (ComputableInPolyTime.prod hlhs hrhs)

/-- `forrelationAmpProgram` is a strict oracle PPT program on `encBits`. -/
theorem isOraclePPTOn_forrelationAmpProgram :
    IsOraclePPTOn encBits encBool forrelationAmpProgram := by
  unfold forrelationAmpProgram
  have hall : ComputableInPolyTime (fun w : List Bool ↦ w.all id) encBits encBool :=
    ComputableInPolyTime.bitsAllWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.snd encBits encBool)
  have hge23 : ComputableInPolyTime (fun w : List Bool ↦ decide (23 ≤ w.length)) encBits encBool :=
    ComputableInPolyTime.unary_le.comp
      (ComputableInPolyTime.prod (ComputableInPolyTime.const 23) ComputableInPolyTime.length_bits)
  have hcond : ComputableInPolyTime (fun w : List Bool ↦ w.all id && decide (23 ≤ w.length))
      encBits encBool :=
    ComputableInPolyTime.bool_and' hall hge23
  have hstep : IsOraclePPTOn (encPair encUnary encUnary) encUnary
      (fun p : ℕ × ℕ ↦ forrelationAmpStep p.1 p.2) := by
    unfold forrelationAmpStep
    have hcomp : IsOraclePPTOn (encPair encUnary encUnary) encBool
        (fun p : ℕ × ℕ ↦ forrelationTwoQueryCompTake p.1) :=
      isOraclePPTOn_forrelationTwoQueryCompTake.preprocess
        (ComputableInPolyTime.fst encUnary encUnary)
    have hadd : ComputableInPolyTime (fun q : (ℕ × ℕ) × Bool ↦ q.1.2 + q.2.toNat)
        (encPair (encPair encUnary encUnary) encBool) encUnary :=
      ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.fst (encPair encUnary encUnary) encBool))
        (ComputableInPolyTime.bool_toUnary.comp
          (ComputableInPolyTime.snd (encPair encUnary encUnary) encBool))
    exact hcomp.map_with hadd
  have hiter : IsOraclePPTOn encUnary encUnary
      (fun n ↦ OracleComp.iterate (forrelationReps n) (forrelationAmpStep n) 0) :=
    IsOraclePPTOn.iterateWith_of_bounded_growth
      computableInPolyTime_forrelationReps
      (ComputableInPolyTime.const 0)
      hstep
      (growth := fun _ ↦ 1)
      (PolyBounded.const 1)
      (fun n acc next hnext ↦ by
        obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        simp only [encUnary_apply, List.length_replicate]
        have := Bool.toNat_le b
        omega)
  have hyes_n : IsOraclePPTOn encUnary encBool
      (fun n ↦ (fun count ↦ forrelationAmpTest n count) <$>
        OracleComp.iterate (forrelationReps n) (forrelationAmpStep n) 0) :=
    hiter.map_with computableInPolyTime_forrelationAmpTest
  have hyes : IsOraclePPTOn encBits encBool
      (fun w ↦ (fun count ↦ forrelationAmpTest w.length count) <$>
        OracleComp.iterate (forrelationReps w.length) (forrelationAmpStep w.length) 0) :=
    hyes_n.preprocess ComputableInPolyTime.length_bits
  have hno : IsOraclePPTOn encBits encBool (fun _ : List Bool ↦ pure false) :=
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) false).isOraclePPTOn
      (Operation := Unit)
  exact IsOraclePPTOn.cond hcond hyes hno

/-! ### Exact Distribution and Hoeffding Amplification -/

private lemma runWith_query_take_eq_of_qubits_le (O : Set (List Bool)) (desc : IQPCircuitDesc)
    {L : ℕ} (hL : desc.qubits ≤ L) :
    ProbOracleComp.runWith (iqpOracle O)
      (List.take L <$> ProbOracleComp.query ((), encIQPCircuitDesc desc)) () =
    ProbOracleComp.runWith (iqpOracle O)
      (ProbOracleComp.query ((), encIQPCircuitDesc desc)) () := by
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, iqpOracle_encIQPCircuitDesc,
    PMF.map_comp]
  congr 1
  funext y
  simp only [Function.comp_apply, Prod.map_apply, id_eq]
  rw [List.take_of_length_le (by simpa using hL)]

private lemma runWith_forrelationSingleQueryCompTake_eq (O : Set (List Bool)) (n : ℕ) :
    ProbOracleComp.runWith (iqpOracle O) (forrelationSingleQueryCompTake n) () =
      ProbOracleComp.runWith (iqpOracle O) (forrelationSingleQueryComp n) () := by
  unfold forrelationSingleQueryCompTake
  rw [forrelationSingleQueryComp_eq]
  rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
  congr 1
  funext coin
  by_cases hmod : n % 2 = 1
  · have hbeq : (n % 2 == 1) = true := by simp [hmod]
    rw [hbeq]
    simp only [hmod, ↓reduceIte]
    cases coin
    · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_bind]
      rw [runWith_query_take_eq_of_qubits_le O (oddCircuitDesc n) (by simp [oddCircuitDesc_qubits])]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind]
      rw [runWith_query_take_eq_of_qubits_le O (evenCircuitDesc n)
        (by simp [evenCircuitDesc_qubits])]
  · have hbeq : (n % 2 == 1) = false := by simp [hmod]
    rw [hbeq]
    simp only [hmod, Bool.false_eq_true, ↓reduceIte]
    cases coin
    · simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_bind]
      rw [runWith_query_take_eq_of_qubits_le O (oddCircuitDescPad n)
        (by simp [oddCircuitDescPad_qubits])]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind]
      rw [runWith_query_take_eq_of_qubits_le O (evenCircuitDescPad n)
        (by simp [evenCircuitDescPad_qubits])]

private lemma runWith_forrelationTwoQueryCompTake_eq (O : Set (List Bool)) (n : ℕ) :
    ProbOracleComp.runWith (iqpOracle O) (forrelationTwoQueryCompTake n) () =
      ProbOracleComp.runWith (iqpOracle O) (forrelationTwoQueryComp n) () := by
  unfold forrelationTwoQueryCompTake
  rw [forrelationTwoQueryComp_eq]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    runWith_forrelationSingleQueryCompTake_eq]
  congr 1
  funext p
  rcases p with ⟨b₁, ⟨⟩⟩
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    runWith_forrelationSingleQueryCompTake_eq]

private lemma pmf_pi_fin_succ {m : ℕ} (μ : PMF Bool) :
    PMF.pi (fun _ : Fin (m + 1) ↦ μ) =
      (PMF.pi (fun _ : Fin m ↦ μ)).bind fun ω ↦ μ.map fun b ↦ Fin.snoc ω b := by
  ext f
  rw [PMF.pi_apply, PMF.bind_apply]
  have hterm : ∀ ω : Fin m → Bool,
      PMF.pi (fun _ : Fin m ↦ μ) ω * (μ.map fun b ↦ Fin.snoc ω b) f =
        if ω = Fin.init f then (∏ i : Fin m, μ (f i.castSucc)) * μ (f (Fin.last m)) else 0 := by
    intro ω
    rw [PMF.pi_apply, PMF.map_apply]
    by_cases hω : ω = Fin.init f
    · subst hω
      simp only [↓reduceIte]
      have hsnoc : Fin.snoc (Fin.init f) (f (Fin.last m)) = f := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]
      rw [tsum_eq_single (f (Fin.last m))]
      · simp [Fin.init, hsnoc]
      · intro b hb
        have hne : f ≠ Fin.snoc (Fin.init f) b := by
          intro heq
          have := congrFun heq (Fin.last m)
          simp at this
          exact hb this.symm
        simp [hne]
    · simp only [hω, ↓reduceIte]
      have hne : ∀ a : Bool, f ≠ Fin.snoc ω a := by
        intro a heq
        apply hω
        ext i
        have := congrFun heq i.castSucc
        simp only [Fin.snoc_castSucc] at this
        exact this.symm
      rw [tsum_eq_zero_iff.mpr (fun a ↦ by simp [hne a]), mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq, Fin.prod_univ_castSucc]

private lemma runWith_iterate_count_eq_pi (oracle : Unit × List Bool → StateT PUnit PMF (List Bool))
    (comp : WordOracleComp Unit Bool) (m : ℕ) :
    (ProbOracleComp.runWith oracle
      (OracleComp.iterate m (fun acc ↦ (fun b ↦ acc + b.toNat) <$> comp) 0) ()).map Prod.fst =
    (PMF.pi fun _ : Fin m ↦ (ProbOracleComp.runWith oracle comp ()).map Prod.fst).map
      fun ω : Fin m → Bool ↦ ∑ j : Fin m, (ω j).toNat := by
  let μ : PMF Bool := (ProbOracleComp.runWith oracle comp ()).map Prod.fst
  change _ = (PMF.pi fun _ : Fin m ↦ μ).map fun ω : Fin m → Bool ↦ ∑ j : Fin m, (ω j).toNat
  induction m with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.pure_map,
      Finset.univ_eq_empty, Finset.sum_empty]
    ext k
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte]
      exact (PMF.pi (fun _ : Fin 0 ↦ μ)).tsum_coe.symm
    · simp only [hk, ↓reduceIte]
      exact (tsum_eq_zero_iff.mpr fun _ ↦ by simp).symm
  | succ m ih =>
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, PMF.map_bind]
    have hstep : (fun x : ℕ × PUnit ↦
        (ProbOracleComp.runWith oracle ((fun b ↦ x.1 + b.toNat) <$> comp) x.2).map Prod.fst) =
        fun x ↦ μ.map fun b ↦ x.1 + b.toNat := by
      funext ⟨acc, ⟨⟩⟩
      rw [ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
      rfl
    rw [hstep]
    have hbind_fst :
        ((ProbOracleComp.runWith oracle
          (OracleComp.iterate m (fun acc ↦ (fun b ↦ acc + b.toNat) <$> comp) 0) ()).bind
          fun x ↦ μ.map fun b ↦ x.1 + b.toNat) =
        ((ProbOracleComp.runWith oracle
          (OracleComp.iterate m (fun acc ↦ (fun b ↦ acc + b.toNat) <$> comp) 0) ()).map
          Prod.fst).bind fun acc ↦ μ.map fun b ↦ acc + b.toNat := by
      rw [PMF.bind_map]
      rfl
    rw [hbind_fst, ih, PMF.bind_map, pmf_pi_fin_succ, PMF.map_bind]
    congr 1
    funext ω
    symm
    rw [PMF.map_comp]
    congr 1
    funext b
    simp [Fin.sum_univ_castSucc]

private lemma two_mul_exp_neg_six_le_one_third :
    2 * Real.exp (-6 : ℝ) ≤ 1 / 3 := by
  have h1 : (7 : ℝ) ≤ Real.exp 6 := by
    have := Real.add_one_le_exp (6 : ℝ)
    linarith
  have hpos : (0 : ℝ) < Real.exp 6 := Real.exp_pos 6
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
  linarith

private lemma pmf_map_apply_eq_toOuterMeasure {α β : Type*} (p : PMF α) (f : α → β) (b : β) :
    (p.map f) b = p.toOuterMeasure {a | f a = b} := by
  rw [PMF.toOuterMeasure_apply, PMF.map_apply]
  congr 1
  funext a
  by_cases h : f a = b
  · simp [h]
  · have h' : b ≠ f a := Ne.symm h
    simp [h, h']

private lemma pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ := by
  have hle : p.toOuterMeasure s ≤ 1 := by
    rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
    exact tsum_le_tsum (fun a ↦ by by_cases ha : a ∈ s <;> simp [ha])
  exact (hle.trans_lt ENNReal.one_lt_top).ne

/-- Every oracle `O` satisfying `SatisfiesForrelationPromise O` puts `forrelationLanguage O` in
`(BPP^IQP)^O`, witnessed by the uniform non-adaptive algorithm `forrelationAmpProgram`. -/
theorem forrelationLanguage_mem_BPPWithIQPOracle {O : Set (List Bool)}
    (hO : SatisfiesForrelationPromise O) :
    forrelationLanguage O ∈ BPPWithIQPOracle O encBits := by
  refine ⟨forrelationAmpProgram, isOraclePPTOn_forrelationAmpProgram, fun w ↦ ?_⟩
  by_cases hvalid : w.all id = true ∧ 23 ≤ w.length
  · set n := w.length with hn_def
    have hn23 : 23 ≤ n := hvalid.2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set m := forrelationReps n
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      dsimp only [m, forrelationReps, forrelationRepConst]
      positivity
    set μ : PMF Bool :=
      (ProbOracleComp.runWith (iqpOracle O) (forrelationTwoQueryCompTake n) ()).map Prod.fst
    set p : ℝ := (μ true).toReal
    have hp_eq : p =
        if Odd n then
          1 / 2 + (1 / 4 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2
        else
          1 / 2 + (1 / 8 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 := by
      dsimp only [p, μ]
      rw [runWith_forrelationTwoQueryCompTake_eq]
      exact theorem_absolute_forrelation O n
    have hrun_prog :
        (ProbOracleComp.runWith (iqpOracle O) (forrelationAmpProgram w) ()).map Prod.fst =
          (PMF.pi fun _ : Fin m ↦ μ).map fun ω : Fin m → Bool ↦
            forrelationAmpTest n (∑ j : Fin m, (ω j).toNat) := by
      have hcond : (w.all id && decide (23 ≤ w.length)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact hvalid
      unfold forrelationAmpProgram
      simp only [hcond, hn_def, ↓reduceIte, ProbOracleComp.runWith_map, PMF.map_comp]
      have hcomp :
          ((Prod.fst : Bool × PUnit → Bool) ∘
            Prod.map (fun count ↦ forrelationAmpTest n count) (id : PUnit → PUnit)) =
            (forrelationAmpTest n) ∘ (Prod.fst : ℕ × PUnit → ℕ) := rfl
      rw [hcomp, ← PMF.map_comp]
      change ((ProbOracleComp.runWith (iqpOracle O)
        (OracleComp.iterate m (fun acc ↦ (fun b ↦ acc + b.toNat) <$>
          forrelationTwoQueryCompTake n) 0) ()).map Prod.fst).map
        (forrelationAmpTest n) = _
      rw [runWith_iterate_count_eq_pi (iqpOracle O) (forrelationTwoQueryCompTake n) m, PMF.map_comp]
      rfl
    set γ : ℝ := (73728 * (n : ℝ) ^ 2)⁻¹
    have hγ_nn : 0 ≤ γ := by positivity
    have hhoeff :
        ((PMF.pi fun _ : Fin m ↦ μ).toOuterMeasure
          {ω : Fin m → Bool | (m : ℝ) * γ ≤
            |(∑ j : Fin m, ((ω j).toNat : ℝ)) - (m : ℝ) * p|}).toReal ≤ 1 / 3 := by
      have h1 := PMF.pi_sum_abs_sub_mean_ge_card_mul
        (p := fun _ : Fin m ↦ μ)
        (score := fun (_ : Fin m) (b : Bool) ↦ (b.toNat : ℝ))
        (fun _ b _ ↦ by cases b <;> simp) hγ_nn
      have hmean : ∑ _ : Fin m, ∑ b : Bool, (μ b).toReal * (b.toNat : ℝ) = (m : ℝ) * p := by
        simp [p]
      simp only [Fintype.card_fin, hmean] at h1
      have hexp : -2 * (m : ℝ) * γ ^ 2 = -6 := by
        dsimp only [m, forrelationReps, forrelationRepConst, γ]
        push_cast
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        ring
      rw [hexp] at h1
      exact h1.trans two_mul_exp_neg_six_le_one_third
    have hmem_iff : w ∈ forrelationLanguage O ↔
        (2304 * (n : ℝ) ^ 2)⁻¹ ≤ forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 := by
      dsimp only [forrelationLanguage, Set.mem_ofPred_eq]
      rw [← hn_def]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hvalid.1, hn23, h⟩⟩
    constructor
    · intro hmem
      have hphi2 : (2304 * (n : ℝ) ^ 2)⁻¹ ≤
          forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 := hmem_iff.mp hmem
      have hp_ge : 1 / 2 + 4 * γ ≤ p := by
        rw [hp_eq]
        dsimp only [γ]
        split_ifs
        · have : (1 / 4 : ℝ) * (2304 * (n : ℝ) ^ 2)⁻¹ ≤
              (1 / 4 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 :=
            mul_le_mul_of_nonneg_left hphi2 (by norm_num)
          have hconst : 4 * (73728 * (n : ℝ) ^ 2)⁻¹ ≤ (1 / 4 : ℝ) * (2304 * (n : ℝ) ^ 2)⁻¹ := by
            rw [mul_inv, mul_inv]
            have : (0 : ℝ) < ((n : ℝ) ^ 2)⁻¹ := by positivity
            nlinarith
          linarith
        · have : (1 / 8 : ℝ) * (2304 * (n : ℝ) ^ 2)⁻¹ ≤
              (1 / 8 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 :=
            mul_le_mul_of_nonneg_left hphi2 (by norm_num)
          have hconst : 4 * (73728 * (n : ℝ) ^ 2)⁻¹ = (1 / 8 : ℝ) * (2304 * (n : ℝ) ^ 2)⁻¹ := by
            have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp
            ring
          linarith
      have hsub : {ω : Fin m → Bool | forrelationAmpTest n (∑ j : Fin m, (ω j).toNat) = false} ⊆
          {ω : Fin m → Bool | (m : ℝ) * γ ≤
            |(∑ j : Fin m, ((ω j).toNat : ℝ)) - (m : ℝ) * p|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, forrelationAmpTest, decide_eq_false_iff_not, not_le] at hω ⊢
        have hnat : ((73728 * n ^ 2 * ∑ j : Fin m, (ω j).toNat : ℕ) : ℝ) <
            (((36864 * n ^ 2 + 3) * m : ℕ) : ℝ) := by exact_mod_cast hω
        push_cast at hnat
        have hsum_cast : (∑ j : Fin m, ((ω j).toNat : ℝ)) =
            ((∑ j : Fin m, (ω j).toNat : ℕ) : ℝ) := by push_cast; rfl
        rw [hsum_cast]
        have hdiv : ((∑ j : Fin m, (ω j).toNat : ℕ) : ℝ) <
            (m : ℝ) * (1 / 2 + 3 * γ) := by
          have hpos : (0 : ℝ) < 73728 * (n : ℝ) ^ 2 := by positivity
          have heq : 73728 * (n : ℝ) ^ 2 * ((m : ℝ) * (1 / 2 + 3 * γ)) =
              (36864 * (n : ℝ) ^ 2 + 3) * (m : ℝ) := by
            dsimp only [γ]
            have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp
            ring
          nlinarith
        have hdiff : (m : ℝ) * γ ≤ (m : ℝ) * p - ((∑ j : Fin m, (ω j).toNat : ℕ) : ℝ) := by
          nlinarith
        have habs : (m : ℝ) * p - ((∑ j : Fin m, (ω j).toNat : ℕ) : ℝ) ≤
            |((∑ j : Fin m, (ω j).toNat : ℕ) : ℝ) - (m : ℝ) * p| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith
      have hfalse_le :
          (((ProbOracleComp.runWith (iqpOracle O) (forrelationAmpProgram w) ()).map Prod.fst)
            false).toReal ≤ 1 / 3 := by
        rw [hrun_prog, pmf_map_apply_eq_toOuterMeasure]
        have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
          ((PMF.pi fun _ : Fin m ↦ μ).toOuterMeasure.mono hsub)
        exact hmono.trans hhoeff
      have hsum1 :
          (((ProbOracleComp.runWith (iqpOracle O) (forrelationAmpProgram w) ()).map Prod.fst)
            false).toReal +
          (((ProbOracleComp.runWith (iqpOracle O) (forrelationAmpProgram w) ()).map Prod.fst)
            true).toReal = 1 := by
        have hts := ((ProbOracleComp.runWith (iqpOracle O) (forrelationAmpProgram w) ()).map
          Prod.fst).tsum_coe
        rw [tsum_bool] at hts
        have hto := congrArg ENNReal.toReal hts
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at hto
        linarith
      linarith
    · intro hnotmem
      have hphi2 : forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 ≤
          (9216 * (n : ℝ) ^ 2)⁻¹ :=
        (hO n hn23).resolve_left fun h ↦ hnotmem (hmem_iff.mpr h)
      have hp_le : p ≤ 1 / 2 + 2 * γ := by
        rw [hp_eq]
        dsimp only [γ]
        split_ifs
        · have : (1 / 4 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 ≤
              (1 / 4 : ℝ) * (9216 * (n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hphi2 (by norm_num)
          have hconst : (1 / 4 : ℝ) * (9216 * (n : ℝ) ^ 2)⁻¹ = 2 * (73728 * (n : ℝ) ^ 2)⁻¹ := by
            have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp
            ring
          linarith
        · have : (1 / 8 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 ≤
              (1 / 8 : ℝ) * (9216 * (n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hphi2 (by norm_num)
          have hconst : (1 / 8 : ℝ) * (9216 * (n : ℝ) ^ 2)⁻¹ ≤ 2 * (73728 * (n : ℝ) ^ 2)⁻¹ := by
            rw [mul_inv, mul_inv]
            have : (0 : ℝ) < ((n : ℝ) ^ 2)⁻¹ := by positivity
            nlinarith
          linarith
      have hsub : {ω : Fin m → Bool | forrelationAmpTest n (∑ j : Fin m, (ω j).toNat) = true} ⊆
          {ω : Fin m → Bool | (m : ℝ) * γ ≤
            |(∑ j : Fin m, ((ω j).toNat : ℝ)) - (m : ℝ) * p|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, forrelationAmpTest, decide_eq_true_eq] at hω ⊢
        have hnat : (((36864 * n ^ 2 + 3) * m : ℕ) : ℝ) ≤
            ((73728 * n ^ 2 * ∑ j : Fin m, (ω j).toNat : ℕ) : ℝ) := by exact_mod_cast hω
        push_cast at hnat
        have hsum_cast : (∑ j : Fin m, ((ω j).toNat : ℝ)) =
            ((∑ j : Fin m, (ω j).toNat : ℕ) : ℝ) := by push_cast; rfl
        rw [hsum_cast]
        have hdiv : (m : ℝ) * (1 / 2 + 3 * γ) ≤ ((∑ j : Fin m, (ω j).toNat : ℕ) : ℝ) := by
          have hpos : (0 : ℝ) < 73728 * (n : ℝ) ^ 2 := by positivity
          have heq : 73728 * (n : ℝ) ^ 2 * ((m : ℝ) * (1 / 2 + 3 * γ)) =
              (36864 * (n : ℝ) ^ 2 + 3) * (m : ℝ) := by
            dsimp only [γ]
            have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp
            ring
          nlinarith
        have hdiff : (m : ℝ) * γ ≤ ((∑ j : Fin m, (ω j).toNat : ℕ) : ℝ) - (m : ℝ) * p := by
          nlinarith
        exact hdiff.trans (le_abs_self _)
      rw [hrun_prog, pmf_map_apply_eq_toOuterMeasure]
      have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        ((PMF.pi fun _ : Fin m ↦ μ).toOuterMeasure.mono hsub)
      exact hmono.trans hhoeff
  · constructor
    · intro hmem
      exact absurd ⟨hmem.1, hmem.2.1⟩ hvalid
    · intro _
      have hcond : (w.all id && decide (23 ≤ w.length)) = false := by
        by_cases h1 : w.all id = true
        · have h2 : ¬23 ≤ w.length := fun h2 ↦ hvalid ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      unfold forrelationAmpProgram
      simp [hcond, ProbOracleComp.runWith_pure]

/-! ### Remark 1 (`iqpmain3.tex:210-212`): Non-Adaptivity of IQP Queries -/

/-- Distribution over the sequence of queries sent to an oracle by `prog`, executed against any
stateless randomized reply handler `reply : Operation × List Bool → PMF (List Bool)`. -/
@[expose]
noncomputable def queryLogDist {Operation α : Type}
    (reply : Operation × List Bool → PMF (List Bool))
    (prog : WordOracleComp Operation α) : PMF (List (Operation × List Bool)) :=
  (ProbOracleComp.runWith
    (fun q (log : List (Operation × List Bool)) ↦ (reply q).map fun ans ↦ (ans, log ++ [q]))
    prog []).map Prod.snd

/-- The single-query circuit description chosen by `forrelationSingleQueryCompTake n` on random
coin `coin : Bool`, depending solely on `n` and `coin`. -/
@[expose]
def singleQueryWord (n : ℕ) (coin : Bool) : List Bool :=
  if n % 2 == 1 then
    if !coin then encIQPCircuitDesc (oddCircuitDesc n) else encIQPCircuitDesc (evenCircuitDesc n)
  else
    if !coin then encIQPCircuitDesc (oddCircuitDescPad n)
    else encIQPCircuitDesc (evenCircuitDescPad n)

private lemma runWith_log_append {Operation α : Type}
    (reply : Operation × List Bool → PMF (List Bool))
    (prog : WordOracleComp Operation α) (log : List (Operation × List Bool)) :
    ProbOracleComp.runWith
      (fun q (l : List (Operation × List Bool)) ↦ (reply q).map fun ans ↦ (ans, l ++ [q]))
      prog log =
    (ProbOracleComp.runWith
      (fun q (l : List (Operation × List Bool)) ↦ (reply q).map fun ans ↦ (ans, l ++ [q]))
      prog []).map fun p ↦ (p.1, log ++ p.2) := by
  let h : Operation × List Bool → StateT (List (Operation × List Bool)) PMF (List Bool) :=
    fun q l ↦ (reply q).map fun ans ↦ (ans, l ++ [q])
  change ProbOracleComp.runWith h prog log =
    (ProbOracleComp.runWith h prog []).map fun p ↦ (p.1, log ++ p.2)
  induction prog using PFunctor.FreeM.induction generalizing log with
  | pure a =>
    simp [ProbOracleComp.runWith_pure]
  | lift_bind q cont ih =>
    have hstep : ∀ (l : List (Operation × List Bool)),
        ProbOracleComp.runWith h ((PFunctor.FreeM.lift q).bind cont) l =
          ((OracleComp.sumHandler (fun n ↦ StateT.lift (ProbComp.unifOracle n)) h q).run l).bind
            fun first ↦ ProbOracleComp.runWith h (cont first.1) first.2 := by
      intro l
      simp only [ProbOracleComp.runWith_eq_run_interpret]
      rfl
    rw [hstep log, hstep []]
    cases q with
    | inl n =>
      change ((ProbComp.unifOracle n).bind fun r ↦ PMF.pure (r, log)).bind
          (fun first ↦ ProbOracleComp.runWith h (cont first.1) first.2) =
        (((ProbComp.unifOracle n).bind fun r ↦ PMF.pure (r, [])).bind
          (fun first ↦ ProbOracleComp.runWith h (cont first.1) first.2)).map
          fun p ↦ (p.1, log ++ p.2)
      rw [PMF.bind_bind, PMF.bind_bind, PMF.map_bind]
      simp only [PMF.pure_bind]
      congr 1
      funext r
      exact ih r log
    | inr req =>
      change ((reply req).map fun ans ↦ (ans, log ++ [req])).bind
          (fun first ↦ ProbOracleComp.runWith h (cont first.1) first.2) =
        (((reply req).map fun ans ↦ (ans, [] ++ [req])).bind
          (fun first ↦ ProbOracleComp.runWith h (cont first.1) first.2)).map
          fun p ↦ (p.1, log ++ p.2)
      rw [PMF.bind_map, PMF.bind_map, PMF.map_bind]
      congr 1
      funext ans
      dsimp only [Function.comp_def, List.nil_append]
      rw [ih ans (log ++ [req]), ih ans [req], PMF.map_comp]
      congr 1
      funext p
      simp [List.append_assoc]

private lemma queryLogDist_singleQuery (reply : Unit × List Bool → PMF (List Bool)) (n : ℕ) :
    queryLogDist reply (forrelationSingleQueryCompTake n) =
      (ProbComp.eval (ProbComp.uniform Bool)).map fun coin ↦ [((), singleQueryWord n coin)] := by
  unfold queryLogDist forrelationSingleQueryCompTake
  rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  congr 1
  funext coin
  dsimp only [Function.comp_def]
  have hbranch : ∀ (w : List Bool) (f : List Bool → Bool),
      (ProbOracleComp.runWith
        (fun q (l : List (Unit × List Bool)) ↦ (reply q).map fun ans ↦ (ans, l ++ [q]))
        (do let y ← List.take (n + 2) <$> ProbOracleComp.query ((), w); pure (f y)) []).map
        Prod.snd = PMF.pure [((), w)] := by
    intro w f
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq, List.nil_append, PMF.pure_map,
      PMF.bind_const]
  unfold singleQueryWord
  split_ifs <;> exact hbranch _ _

private lemma queryLogDist_bind_of_const {Operation α β : Type}
    (reply : Operation × List Bool → PMF (List Bool))
    (prog : WordOracleComp Operation α) (next : α → WordOracleComp Operation β)
    (d : PMF (List (Operation × List Bool)))
    (hnext : ∀ a, queryLogDist reply (next a) = d) :
    queryLogDist reply (prog >>= next) =
      (queryLogDist reply prog).bind fun l₁ ↦ d.map fun l₂ ↦ l₁ ++ l₂ := by
  unfold queryLogDist
  rw [ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_map]
  congr 1
  funext ⟨a, l₁⟩
  rw [runWith_log_append, PMF.map_comp]
  have hcomp : (Prod.snd ∘ fun p : β × List (Operation × List Bool) ↦ (p.1, l₁ ++ p.2)) =
      (fun l₂ ↦ l₁ ++ l₂) ∘ Prod.snd := rfl
  rw [hcomp, ← PMF.map_comp]
  exact congrArg (PMF.map fun l₂ ↦ l₁ ++ l₂) (hnext a)

private lemma queryLogDist_map {Operation α β : Type}
    (reply : Operation × List Bool → PMF (List Bool))
    (f : α → β) (prog : WordOracleComp Operation α) :
    queryLogDist reply (f <$> prog) = queryLogDist reply prog := by
  unfold queryLogDist
  rw [ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

private lemma queryLogDist_twoQuery (reply : Unit × List Bool → PMF (List Bool)) (n : ℕ) :
    queryLogDist reply (forrelationTwoQueryCompTake n) =
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun c₁ ↦
        (ProbComp.eval (ProbComp.uniform Bool)).map fun c₂ ↦
          [((), singleQueryWord n c₁), ((), singleQueryWord n c₂)] := by
  unfold forrelationTwoQueryCompTake
  have hnext : ∀ b₁ : Bool,
      queryLogDist reply (do let b₂ ← forrelationSingleQueryCompTake n; pure (b₁ == b₂)) =
        (ProbComp.eval (ProbComp.uniform Bool)).map fun c₂ ↦ [((), singleQueryWord n c₂)] := by
    intro b₁
    rw [bind_pure_comp, queryLogDist_map, queryLogDist_singleQuery]
  rw [queryLogDist_bind_of_const reply _ _ _ hnext, queryLogDist_singleQuery, PMF.bind_map]
  congr 1
  funext c₁
  dsimp only [Function.comp_def]
  rw [PMF.map_comp]
  rfl

/-- Canonical oracle-independent distribution of the `2 m` IQP circuit-description queries issued
by `m` iterations of `forrelationAmpStep n`. -/
@[expose]
noncomputable def forrelationAmpQueryDist (n : ℕ) : ℕ → PMF (List (Unit × List Bool))
  | 0 => PMF.pure []
  | m + 1 =>
    (forrelationAmpQueryDist n m).bind fun l₁ ↦
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun c₁ ↦
        (ProbComp.eval (ProbComp.uniform Bool)).map fun c₂ ↦
          l₁ ++ [((), singleQueryWord n c₁), ((), singleQueryWord n c₂)]

private lemma length_of_mem_support_forrelationAmpQueryDist (n m : ℕ)
    {qs : List (Unit × List Bool)} (hqs : qs ∈ (forrelationAmpQueryDist n m).support) :
    qs.length = 2 * m := by
  induction m generalizing qs with
  | zero =>
    simp only [forrelationAmpQueryDist, PMF.mem_support_pure_iff] at hqs
    simp [hqs]
  | succ m ih =>
    simp only [forrelationAmpQueryDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hqs
    obtain ⟨l₁, hl₁, c₁, -, c₂, -, rfl⟩ := hqs
    have hl := ih hl₁
    simp [hl]
    omega

private lemma queryLogDist_iterate_ampStep (reply : Unit × List Bool → PMF (List Bool))
    (n m : ℕ) :
    queryLogDist reply (OracleComp.iterate m (forrelationAmpStep n) 0) =
      forrelationAmpQueryDist n m := by
  induction m with
  | zero =>
    simp [queryLogDist, forrelationAmpQueryDist, ProbOracleComp.runWith_pure]
  | succ m ih =>
    rw [OracleComp.iterate_succ]
    have hstep : ∀ acc : ℕ, queryLogDist reply (forrelationAmpStep n acc) =
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun c₁ ↦
          (ProbComp.eval (ProbComp.uniform Bool)).map fun c₂ ↦
            [((), singleQueryWord n c₁), ((), singleQueryWord n c₂)] := by
      intro acc
      unfold forrelationAmpStep
      rw [queryLogDist_map, queryLogDist_twoQuery]
    rw [queryLogDist_bind_of_const reply _ _ _ hstep, ih]
    simp only [forrelationAmpQueryDist]
    congr 1
    funext l₁
    rw [PMF.map_bind]
    congr 1
    funext c₁
    rw [PMF.map_comp]
    rfl

/-- **Remark 1** (`iqpmain3.tex:210-212`): `forrelationAmpProgram` makes strictly non-adaptive
queries to the IQP oracle — for every input `w` and any two randomized oracle reply handlers
`reply₁, reply₂`, the distribution over the sequence of emitted IQP queries is identical, and on
every valid input `w = 1ⁿ` (`n ≥ 23`) every query trace has deterministic length
`2 * forrelationReps n = O(n⁴)`. -/
theorem remark_nonadaptive_forrelationAmpProgram (w : List Bool)
    (reply₁ reply₂ : Unit × List Bool → PMF (List Bool)) :
    queryLogDist reply₁ (forrelationAmpProgram w) =
      queryLogDist reply₂ (forrelationAmpProgram w) ∧
    (w.all id = true → 23 ≤ w.length →
      ∀ qs ∈ (queryLogDist reply₁ (forrelationAmpProgram w)).support,
        qs.length = 2 * forrelationReps w.length) := by
  unfold forrelationAmpProgram
  by_cases hcond : (w.all id && decide (23 ≤ w.length)) = true
  · simp only [hcond, ↓reduceIte, queryLogDist_map, queryLogDist_iterate_ampStep]
    exact ⟨trivial, fun _ _ qs hqs ↦
      length_of_mem_support_forrelationAmpQueryDist w.length (forrelationReps w.length) hqs⟩
  · have hfalse : (w.all id && decide (23 ≤ w.length)) = false := Bool.eq_false_iff.mpr hcond
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, fun hall hlen ↦ ?_⟩
    · simp [queryLogDist, ProbOracleComp.runWith_pure]
    · simp [hall, hlen] at hfalse

/-- Non-vacuity witness: `forrelationLanguage ∅ ∈ BPPWithIQPOracle ∅ encBits` (`BPPIQP encBits`). -/
theorem forrelationLanguage_empty_mem_BPPIQP :
    forrelationLanguage ∅ ∈ BPPIQP encBits :=
  forrelationLanguage_mem_BPPWithIQPOracle satisfiesForrelationPromise_empty

end Papers.arxiv_2604_15248
