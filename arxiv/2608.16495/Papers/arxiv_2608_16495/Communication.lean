module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex May, Philip Verduyn Lunel, "Quantum
   gate lower bounds for loss-tolerant position verification", arXiv:2608.16495,
   https://arxiv.org/abs/2608.16495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2608_16495.BB84
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous message passing (`SMP*`) and inner-product lower bounds (Section 2.2)

Formalization of Section 2.2 of Alex May and Philip Verduyn Lunel, *Quantum gate lower bounds for
loss-tolerant position verification* (`arXiv:2608.16495`), covering:

* Definition `def:SMP` (`main.tex:496–507`): classical (`SMP`) and entanglement-assisted (`SMP*`)
  simultaneous message passing protocols and complexity `SMP_{μ,ε}(f)`, `SMP*_{μ,ε}(f)`.
* Entanglement-assisted one-way classical communication complexity `R1*_{μ,ε,A→B}(f)` and
  `R1*_{μ,ε,B→A}(f)` (`main.tex:531–543`), and the decomposition inequality (`eq:SMPandR`,
  `main.tex:539`) `SMP*_{μ,ε}(f) ≥ R1*_{μ,ε,A→B}(f) + R1*_{μ,ε,B→A}(f)`.
* The inner product function `IP_n(x, y) = x ⬝ᵥ y` (mod 2) (`main.tex:511`) and an unconditional
  proof under standard Lean axioms of the one-way bound
  `R1*_{u,ε}(IP_n) ≥ n + 2 log₂(1 - 2ε)` and the boxed SMP* lower bound (`main.tex:546`)
  `SMP*_{u,ε}(IP_n) ≥ n + 2 log₂(1 - 2ε)` for `0 ≤ ε < 1/2`.

## Main definitions

* `SMPProtocol`, `smpComplexity`: classical simultaneous message passing with shared randomness.
* `SMPStarProtocol`, `smpStarComplexity`: entanglement-assisted simultaneous message passing.
* `OneWayABProtocol`, `OneWayBAProtocol`, `oneWayABComplexity`, `oneWayBAComplexity`: one-way
  entanglement-assisted classical protocols.
* `innerProduct`, `uniformInputDist`: the inner product function `IP_n` and uniform distribution.

## Main results

* `oneWayABComplexity_add_oneWayBAComplexity_le_smpStarComplexity`: Eq. `eq:SMPandR`.
* `oneWayAB_innerProduct_cost_lower_bound`, `oneWayBA_innerProduct_cost_lower_bound`:
  unconditional one-way entanglement-assisted lower bounds for `IP_n`.
* `smpStarComplexity_innerProduct_lower_bound`: `SMP*_{u,ε}(IP_n) ≥ n + 2 log₂(1 - 2ε)`.
-/

public section

namespace Papers.arxiv_2608_16495

open Matrix Finset Cslib Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Inner product function and uniform input distribution -/

/-- The Boolean inner product function `IP_n(x, y) = ∑_i x_i y_i mod 2` (`main.tex:511`),
reusing `Cslib.BitString` (`Fin n → Bool`) with Mathlib's `BooleanRing Bool`. -/
def innerProduct (n : ℕ) (x y : BitString n) : Bool :=
  x ⬝ᵥ y

/-- Formula for `innerProduct n x y` as a Boolean dot product. -/
theorem innerProduct_apply (n : ℕ) (x y : BitString n) : innerProduct n x y = x ⬝ᵥ y := by rfl

/-- `innerProduct n` is symmetric in `x` and `y`. -/
theorem innerProduct_comm (n : ℕ) (x y : BitString n) :
    innerProduct n x y = innerProduct n y x :=
  dotProduct_comm x y

/-- The uniform distribution `u` over `{0, 1}^n × {0, 1}^n`. -/
noncomputable def uniformInputDist (n : ℕ) : PMF (BitString n × BitString n) :=
  PMF.ofFintype (fun _ => (((2 ^ n * 2 ^ n : ℕ) : ENNReal))⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, BitString.card, nsmul_eq_mul]
    have hpos : ((2 ^ n * 2 ^ n : ℕ) : ENNReal) ≠ 0 := by positivity
    have htop : ((2 ^ n * 2 ^ n : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    exact ENNReal.mul_inv_cancel hpos htop

/-- Every input pair `(x, y)` has uniform probability `2^(-2n)` in `ℝ≥0∞`. -/
theorem uniformInputDist_apply (n : ℕ) (xy : BitString n × BitString n) :
    uniformInputDist n xy = (((2 ^ n * 2 ^ n : ℕ) : ENNReal))⁻¹ := by
  rw [uniformInputDist, PMF.ofFintype_apply]

/-- Every input pair `(x, y)` has uniform weight `2^(-2n)`. -/
theorem uniformInputDist_toReal (n : ℕ) (xy : BitString n × BitString n) :
    (uniformInputDist n xy).toReal = ((2 : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ := by
  rw [uniformInputDist_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ### Classical SMP protocols (Definition `def:SMP`, `main.tex:496–505`) -/

/-- A classical simultaneous message passing (`SMP`) protocol with shared randomness for
`f : {0, 1}^n × {0, 1}^n → {0, 1}` (`main.tex` Definition `def:SMP`). -/
structure SMPProtocol {n : ℕ} (f : BitString n → BitString n → Bool) where
  /-- Shared randomness index type. -/
  Ω : Type
  /-- `Fintype` instance for `Ω`. -/
  [fintypeΩ : Fintype Ω]
  /-- `DecidableEq` instance for `Ω`. -/
  [decEqΩ : DecidableEq Ω]
  /-- Distribution over the shared randomness. -/
  randDist : PMF Ω
  /-- Alice's finite nonempty message alphabet. -/
  M_A : Type
  /-- `Fintype` instance for `M_A`. -/
  [fintypeMA : Fintype M_A]
  /-- `DecidableEq` instance for `M_A`. -/
  [decEqMA : DecidableEq M_A]
  [nonemptyMA : Nonempty M_A]
  /-- Bob's finite nonempty message alphabet. -/
  M_B : Type
  /-- `Fintype` instance for `M_B`. -/
  [fintypeMB : Fintype M_B]
  /-- `DecidableEq` instance for `M_B`. -/
  [decEqMB : DecidableEq M_B]
  [nonemptyMB : Nonempty M_B]
  /-- Alice's message function given shared randomness `ω` and input `x`. -/
  alice : Ω → BitString n → M_A
  /-- Bob's message function given shared randomness `ω` and input `y`. -/
  bob : Ω → BitString n → M_B
  /-- Referee's probability of outputting `true` on messages `(mA, mB)`. -/
  refProb : M_A → M_B → ℝ
  /-- Referee output probabilities are nonnegative. -/
  refProb_nonneg : ∀ mA mB, 0 ≤ refProb mA mB
  /-- Referee output probabilities are at most `1`. -/
  refProb_le_one : ∀ mA mB, refProb mA mB ≤ 1

namespace SMPProtocol

variable {n : ℕ} {f : BitString n → BitString n → Bool}

instance instFintypeΩ (P : SMPProtocol f) : Fintype P.Ω := P.fintypeΩ
instance instDecEqΩ (P : SMPProtocol f) : DecidableEq P.Ω := P.decEqΩ
instance instFintypeMA (P : SMPProtocol f) : Fintype P.M_A := P.fintypeMA
instance instDecEqMA (P : SMPProtocol f) : DecidableEq P.M_A := P.decEqMA
instance instNonemptyMA (P : SMPProtocol f) : Nonempty P.M_A := P.nonemptyMA
instance instFintypeMB (P : SMPProtocol f) : Fintype P.M_B := P.fintypeMB
instance instDecEqMB (P : SMPProtocol f) : DecidableEq P.M_B := P.decEqMB
instance instNonemptyMB (P : SMPProtocol f) : Nonempty P.M_B := P.nonemptyMB

/-- Success probability of a classical SMP protocol on fixed input `(x, y)`. -/
noncomputable def successProbAt (P : SMPProtocol f) (x y : BitString n) : ℝ :=
  ∑ ω : P.Ω, (P.randDist ω).toReal *
    (if f x y then P.refProb (P.alice ω x) (P.bob ω y)
     else 1 - P.refProb (P.alice ω x) (P.bob ω y))

/-- Average winning probability of a classical SMP protocol under input distribution `μ`. -/
noncomputable def winProb (P : SMPProtocol f) (μ : PMF (BitString n × BitString n)) : ℝ :=
  ∑ xy : BitString n × BitString n, (μ xy).toReal * P.successProbAt xy.1 xy.2

/-- A classical SMP protocol is `ε`-correct on `μ` if `Pr[P(x, y) = f(x, y)] ≥ 1 - ε`. -/
def IsCorrect (P : SMPProtocol f) (μ : PMF (BitString n × BitString n)) (ε : ℝ) : Prop :=
  1 - ε ≤ P.winProb μ

/-- Communication cost `log₂ |M_A| + log₂ |M_B|` in bits (equal to `|m_A| + |m_B|` for
fixed-length bitstrings). -/
noncomputable def cost (P : SMPProtocol f) : ℝ :=
  Real.logb 2 (Fintype.card P.M_A) + Real.logb 2 (Fintype.card P.M_B)

/-- Every classical SMP protocol has nonnegative communication cost. -/
theorem cost_nonneg (P : SMPProtocol f) : 0 ≤ P.cost := by
  unfold cost
  have hA : (1 : ℝ) ≤ Fintype.card P.M_A := by exact_mod_cast Fintype.card_pos (α := P.M_A)
  have hB : (1 : ℝ) ≤ Fintype.card P.M_B := by exact_mod_cast Fintype.card_pos (α := P.M_B)
  exact add_nonneg (Real.logb_nonneg one_lt_two hA) (Real.logb_nonneg one_lt_two hB)

end SMPProtocol

/-- The classical `ε`-SMP complexity `SMP_{μ,ε}(f)` (`main.tex:504`). -/
noncomputable def smpComplexity {n : ℕ} (f : BitString n → BitString n → Bool)
    (μ : PMF (BitString n × BitString n)) (ε : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ P : SMPProtocol f, P.IsCorrect μ ε ∧ P.cost = c }

/-! ### Entanglement-assisted `SMP*` protocols (Definition `def:SMP`, `main.tex:506`) -/

/-- An entanglement-assisted simultaneous message passing (`SMP*`) protocol for
`f : {0, 1}^n × {0, 1}^n → {0, 1}` (`main.tex` Definition `def:SMP`, line 506): Alice and Bob
share an arbitrary finite-dimensional bipartite quantum state `σ_{AB}`, apply local POVMs
depending on `x` and `y` to produce classical messages `(m_A, m_B)`, and the referee outputs a
randomized bit from `(m_A, m_B)`. -/
structure SMPStarProtocol {n : ℕ} (f : BitString n → BitString n → Bool) where
  /-- Basis index type of Alice's share of the entangled state. -/
  ιA : Type
  /-- `Fintype` instance for `ιA`. -/
  [fintypeA : Fintype ιA]
  /-- `DecidableEq` instance for `ιA`. -/
  [decEqA : DecidableEq ιA]
  [nonemptyA : Nonempty ιA]
  /-- Basis index type of Bob's share of the entangled state. -/
  ιB : Type
  /-- `Fintype` instance for `ιB`. -/
  [fintypeB : Fintype ιB]
  /-- `DecidableEq` instance for `ιB`. -/
  [decEqB : DecidableEq ιB]
  [nonemptyB : Nonempty ιB]
  /-- Alice's finite nonempty message alphabet. -/
  M_A : Type
  /-- `Fintype` instance for `M_A`. -/
  [fintypeMA : Fintype M_A]
  /-- `DecidableEq` instance for `M_A`. -/
  [decEqMA : DecidableEq M_A]
  [nonemptyMA : Nonempty M_A]
  /-- Bob's finite nonempty message alphabet. -/
  M_B : Type
  /-- `Fintype` instance for `M_B`. -/
  [fintypeMB : Fintype M_B]
  /-- `DecidableEq` instance for `M_B`. -/
  [decEqMB : DecidableEq M_B]
  [nonemptyMB : Nonempty M_B]
  /-- Shared bipartite quantum resource state `σ_{AB}`. -/
  state : Matrix (ιA × ιB) (ιA × ιB) ℂ
  /-- The shared resource is a density matrix. -/
  isDensityMatrix : IsDensityMatrix state
  /-- Alice's local POVM producing her classical message `m_A` on input `x`. -/
  alicePOVM : BitString n → POVM M_A ιA
  /-- Bob's local POVM producing his classical message `m_B` on input `y`. -/
  bobPOVM : BitString n → POVM M_B ιB
  /-- Referee's probability of outputting `true` on messages `(m_A, m_B)`. -/
  refProb : M_A → M_B → ℝ
  /-- Referee output probabilities are nonnegative. -/
  refProb_nonneg : ∀ mA mB, 0 ≤ refProb mA mB
  /-- Referee output probabilities are at most `1`. -/
  refProb_le_one : ∀ mA mB, refProb mA mB ≤ 1

namespace SMPStarProtocol

variable {n : ℕ} {f : BitString n → BitString n → Bool}

instance instFintypeA (P : SMPStarProtocol f) : Fintype P.ιA := P.fintypeA
instance instDecEqA (P : SMPStarProtocol f) : DecidableEq P.ιA := P.decEqA
instance instNonemptyA (P : SMPStarProtocol f) : Nonempty P.ιA := P.nonemptyA
instance instFintypeB (P : SMPStarProtocol f) : Fintype P.ιB := P.fintypeB
instance instDecEqB (P : SMPStarProtocol f) : DecidableEq P.ιB := P.decEqB
instance instNonemptyB (P : SMPStarProtocol f) : Nonempty P.ιB := P.nonemptyB
instance instFintypeMA (P : SMPStarProtocol f) : Fintype P.M_A := P.fintypeMA
instance instDecEqMA (P : SMPStarProtocol f) : DecidableEq P.M_A := P.decEqMA
instance instNonemptyMA (P : SMPStarProtocol f) : Nonempty P.M_A := P.nonemptyMA
instance instFintypeMB (P : SMPStarProtocol f) : Fintype P.M_B := P.fintypeMB
instance instDecEqMB (P : SMPStarProtocol f) : DecidableEq P.M_B := P.decEqMB
instance instNonemptyMB (P : SMPStarProtocol f) : Nonempty P.M_B := P.nonemptyMB

/-- Joint probability `Pr[m_A, m_B | x, y]` that Alice sends `m_A` and Bob sends `m_B`. -/
noncomputable def msgProb (P : SMPStarProtocol f) (x y : BitString n)
    (mA : P.M_A) (mB : P.M_B) : ℝ :=
  (((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB) * P.state).trace.re

/-- Born-rule trace formula for `msgProb`. -/
theorem msgProb_eq_trace (P : SMPStarProtocol f) (x y : BitString n)
    (mA : P.M_A) (mB : P.M_B) :
    P.msgProb x y mA mB =
      (((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB) * P.state).trace.re := by rfl

/-- Message probabilities are nonnegative. -/
theorem msgProb_nonneg (P : SMPStarProtocol f) (x y : BitString n) (mA : P.M_A) (mB : P.M_B) :
    0 ≤ P.msgProb x y mA mB :=
  re_trace_mul_nonneg
    (((P.alicePOVM x).posSemidef mA).kronecker ((P.bobPOVM y).posSemidef mB))
    P.isDensityMatrix.posSemidef

/-- Message probabilities sum to `1` for every `(x, y)`. -/
theorem sum_msgProb (P : SMPStarProtocol f) (x y : BitString n) :
    ∑ mA : P.M_A, ∑ mB : P.M_B, P.msgProb x y mA mB = 1 := by
  have hkr : ∑ mA : P.M_A, ∑ mB : P.M_B,
      (P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB =
      (1 : Matrix (P.ιA × P.ιB) (P.ιA × P.ιB) ℂ) := by
    have h := ((P.alicePOVM x).kronecker (P.bobPOVM y)).sum_effect
    rwa [Fintype.sum_prod_type] at h
  dsimp only [msgProb]
  simp_rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [hkr, Matrix.one_mul, isDensityMatrix_re_trace_eq_one P.isDensityMatrix]

/-- Success probability of an `SMP*` protocol on fixed input `(x, y)`. -/
noncomputable def successProbAt (P : SMPStarProtocol f) (x y : BitString n) : ℝ :=
  ∑ mA : P.M_A, ∑ mB : P.M_B, P.msgProb x y mA mB *
    (if f x y then P.refProb mA mB else 1 - P.refProb mA mB)

/-- Expansion of `successProbAt` as an expectation over `(mA, mB)`. -/
theorem successProbAt_eq_sum (P : SMPStarProtocol f) (x y : BitString n) :
    P.successProbAt x y =
      ∑ mA : P.M_A, ∑ mB : P.M_B, P.msgProb x y mA mB *
        (if f x y then P.refProb mA mB else 1 - P.refProb mA mB) := by rfl

/-- For every input `(x, y)`, `successProbAt P x y ≤ 1`. -/
theorem successProbAt_le_one (P : SMPStarProtocol f) (x y : BitString n) :
    P.successProbAt x y ≤ 1 := by
  calc P.successProbAt x y
      ≤ ∑ mA : P.M_A, ∑ mB : P.M_B, P.msgProb x y mA mB * 1 := by
        refine Finset.sum_le_sum fun mA _ => Finset.sum_le_sum fun mB _ =>
          mul_le_mul_of_nonneg_left ?_ (P.msgProb_nonneg x y mA mB)
        split_ifs
        · exact P.refProb_le_one mA mB
        · linarith [P.refProb_nonneg mA mB]
    _ = 1 := by simp only [mul_one, P.sum_msgProb]

/-- Average winning probability of an `SMP*` protocol under input distribution `μ`. -/
noncomputable def winProb (P : SMPStarProtocol f) (μ : PMF (BitString n × BitString n)) : ℝ :=
  ∑ xy : BitString n × BitString n, (μ xy).toReal * P.successProbAt xy.1 xy.2

/-- Expansion of `winProb` as a `μ`-expectation over inputs `(x, y)`. -/
theorem winProb_eq_sum (P : SMPStarProtocol f) (μ : PMF (BitString n × BitString n)) :
    P.winProb μ =
      ∑ xy : BitString n × BitString n, (μ xy).toReal * P.successProbAt xy.1 xy.2 := by rfl

/-- Every `SMP*` protocol has winning probability at most `1`. -/
theorem winProb_le_one (P : SMPStarProtocol f) (μ : PMF (BitString n × BitString n)) :
    P.winProb μ ≤ 1 := by
  calc P.winProb μ
      ≤ ∑ xy : BitString n × BitString n, (μ xy).toReal * 1 := by
        refine Finset.sum_le_sum fun xy _ =>
          mul_le_mul_of_nonneg_left (P.successProbAt_le_one xy.1 xy.2) ENNReal.toReal_nonneg
    _ = 1 := by
        simp only [mul_one]
        have hsum : ∑ xy : BitString n × BitString n, μ xy = 1 := by
          simpa only [tsum_fintype] using μ.tsum_coe
        have hne : ∀ xy ∈ (Finset.univ : Finset (BitString n × BitString n)), μ xy ≠ ⊤ :=
          fun xy _ => μ.apply_ne_top xy
        rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- An `SMP*` protocol is `ε`-correct on `μ` if `Pr[P(x, y) = f(x, y)] ≥ 1 - ε`. -/
def IsCorrect (P : SMPStarProtocol f) (μ : PMF (BitString n × BitString n)) (ε : ℝ) : Prop :=
  1 - ε ≤ P.winProb μ

/-- Characterization of `SMPStarProtocol.IsCorrect`. -/
theorem isCorrect_iff (P : SMPStarProtocol f) (μ : PMF (BitString n × BitString n)) (ε : ℝ) :
    P.IsCorrect μ ε ↔ 1 - ε ≤ P.winProb μ := Iff.rfl

/-- No `SMP*` protocol can be `ε`-correct for `ε < 0`. -/
theorem not_isCorrect_of_neg (P : SMPStarProtocol f) (μ : PMF (BitString n × BitString n))
    {ε : ℝ} (hε : ε < 0) : ¬ P.IsCorrect μ ε := by
  intro h
  dsimp [IsCorrect] at h
  linarith [P.winProb_le_one μ]

/-- Communication cost `log₂ |M_A| + log₂ |M_B|` in bits. When messages are fixed-length bitstrings
`M_A = BitString k_A`, `M_B = BitString k_B`, this equals `k_A + k_B` (`cost_bitstring`). -/
noncomputable def cost (P : SMPStarProtocol f) : ℝ :=
  Real.logb 2 (Fintype.card P.M_A) + Real.logb 2 (Fintype.card P.M_B)

/-- Explicit log-cardinality sum formula for `SMPStarProtocol.cost`. -/
theorem cost_eq_add_logb (P : SMPStarProtocol f) :
    P.cost = Real.logb 2 (Fintype.card P.M_A) + Real.logb 2 (Fintype.card P.M_B) := by rfl

/-- Every `SMP*` protocol has nonnegative communication cost. -/
theorem cost_nonneg (P : SMPStarProtocol f) : 0 ≤ P.cost := by
  unfold cost
  have hA : (1 : ℝ) ≤ Fintype.card P.M_A := by exact_mod_cast Fintype.card_pos (α := P.M_A)
  have hB : (1 : ℝ) ≤ Fintype.card P.M_B := by exact_mod_cast Fintype.card_pos (α := P.M_B)
  exact add_nonneg (Real.logb_nonneg one_lt_two hA) (Real.logb_nonneg one_lt_two hB)

/-- For fixed-length bitstring alphabets `BitString kA` and `BitString kB`, `cost` equals the
bit length `kA + kB`. -/
theorem cost_bitstring {kA kB : ℕ} (P : SMPStarProtocol f)
    (hA : Fintype.card P.M_A = Fintype.card (BitString kA))
    (hB : Fintype.card P.M_B = Fintype.card (BitString kB)) :
    P.cost = (kA : ℝ) + (kB : ℝ) := by
  rw [cost, hA, hB, BitString.logb_card, BitString.logb_card]

/-- Trivial `2n`-bit `SMP*` protocol in which Alice sends `x` and Bob sends `y`, achieving
winning probability `1`. -/
noncomputable def trivial (f : BitString n → BitString n → Bool) : SMPStarProtocol f where
  ιA := Unit
  ιB := Unit
  M_A := BitString n
  M_B := BitString n
  state := 1
  isDensityMatrix := ⟨Matrix.PosSemidef.one, by simp [Matrix.trace]⟩
  alicePOVM x := POVM.const x
  bobPOVM y := POVM.const y
  refProb x y := if f x y then 1 else 0
  refProb_nonneg x y := by split_ifs <;> norm_num
  refProb_le_one x y := by split_ifs <;> norm_num

/-- The trivial `2n`-bit protocol succeeds with probability `1` on every distribution `μ`. -/
theorem trivial_winProb (f : BitString n → BitString n → Bool)
    (μ : PMF (BitString n × BitString n)) : (trivial f).winProb μ = 1 := by
  have hat (x y : BitString n) : (trivial f).successProbAt x y = 1 := by
    dsimp only [successProbAt, msgProb, trivial, POVM.const]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, Matrix.one_kronecker_one, Matrix.mul_one]
        have htr : (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ).trace.re = 1 := by
          simp [Matrix.trace]
        rw [htr, one_mul]
        cases f x y <;> norm_num
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha]
    · simp
  simp only [winProb, hat, mul_one]
  have hsum : ∑ xy : BitString n × BitString n, μ xy = 1 := by
    simpa only [tsum_fintype] using μ.tsum_coe
  have hne : ∀ xy ∈ (Finset.univ : Finset (BitString n × BitString n)), μ xy ≠ ⊤ :=
    fun xy _ => μ.apply_ne_top xy
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- Every classical `SMPProtocol` embeds into an `SMPStarProtocol` with the same cost and
winning probability by encoding the shared randomness as a classical separable state. -/
noncomputable def ofSMP (P : SMPProtocol f) : SMPStarProtocol f where
  ιA := P.Ω
  ιB := P.Ω
  nonemptyA := ⟨Classical.choice (by
    by_contra h
    have hempty : IsEmpty P.Ω := not_nonempty_iff.mp h
    have hsum : ∑ ω : P.Ω, P.randDist ω = 1 := by
      simpa only [tsum_fintype] using P.randDist.tsum_coe
    simp [Finset.univ_eq_empty] at hsum)⟩
  nonemptyB := ⟨Classical.choice (by
    by_contra h
    have hempty : IsEmpty P.Ω := not_nonempty_iff.mp h
    have hsum : ∑ ω : P.Ω, P.randDist ω = 1 := by
      simpa only [tsum_fintype] using P.randDist.tsum_coe
    simp [Finset.univ_eq_empty] at hsum)⟩
  M_A := P.M_A
  M_B := P.M_B
  state := ∑ ω : P.Ω, ((P.randDist ω).toReal : ℂ) •
    (Matrix.single ω ω (1 : ℂ) ⊗ₖ Matrix.single ω ω (1 : ℂ))
  isDensityMatrix := by
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_sum _ fun ω _ => ?_
      have hs : (Matrix.single ω ω (1 : ℂ)).PosSemidef := by
        simpa only [POVM.basis_effect] using (POVM.basis (ι := P.Ω)).posSemidef ω
      exact posSemidef_ofReal_smul (hs.kronecker hs) ENNReal.toReal_nonneg
    · rw [Matrix.trace_sum]
      have hterm (ω : P.Ω) :
          (((P.randDist ω).toReal : ℂ) •
            (Matrix.single ω ω (1 : ℂ) ⊗ₖ Matrix.single ω ω (1 : ℂ))).trace =
          ((P.randDist ω).toReal : ℂ) := by
        rw [Matrix.trace_smul, Matrix.trace_kronecker]
        have hs : (Matrix.single ω ω (1 : ℂ)).trace = 1 := by simp [Matrix.trace, Matrix.single]
        rw [hs, mul_one, smul_eq_mul, mul_one]
      simp_rw [hterm, ← Complex.ofReal_sum]
      have hsum : ∑ ω : P.Ω, P.randDist ω = 1 := by
        simpa only [tsum_fintype] using P.randDist.tsum_coe
      have hne : ∀ ω ∈ (Finset.univ : Finset P.Ω), P.randDist ω ≠ ⊤ :=
        fun ω _ => P.randDist.apply_ne_top ω
      rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one, Complex.ofReal_one]
  alicePOVM x := {
    effect mA := ∑ ω : P.Ω, if P.alice ω x = mA then Matrix.single ω ω (1 : ℂ) else 0
    posSemidef mA := Matrix.posSemidef_sum _ fun ω _ => by
      split_ifs
      · simpa only [POVM.basis_effect] using (POVM.basis (ι := P.Ω)).posSemidef ω
      · exact Matrix.PosSemidef.zero
    sum_effect := by
      rw [Finset.sum_comm]
      have hinner (ω : P.Ω) :
          (∑ mA : P.M_A, if P.alice ω x = mA then Matrix.single ω ω (1 : ℂ) else 0) =
            Matrix.single ω ω (1 : ℂ) := by
        rw [Finset.sum_eq_single (P.alice ω x)]
        · simp
        · intro mA _ hm; simp [Ne.symm hm]
        · simp
      simp_rw [hinner]
      simpa only [POVM.basis_effect] using (POVM.basis (ι := P.Ω)).sum_effect
  }
  bobPOVM y := {
    effect mB := ∑ ω : P.Ω, if P.bob ω y = mB then Matrix.single ω ω (1 : ℂ) else 0
    posSemidef mB := Matrix.posSemidef_sum _ fun ω _ => by
      split_ifs
      · simpa only [POVM.basis_effect] using (POVM.basis (ι := P.Ω)).posSemidef ω
      · exact Matrix.PosSemidef.zero
    sum_effect := by
      rw [Finset.sum_comm]
      have hinner (ω : P.Ω) :
          (∑ mB : P.M_B, if P.bob ω y = mB then Matrix.single ω ω (1 : ℂ) else 0) =
            Matrix.single ω ω (1 : ℂ) := by
        rw [Finset.sum_eq_single (P.bob ω y)]
        · simp
        · intro mB _ hm; simp [Ne.symm hm]
        · simp
      simp_rw [hinner]
      simpa only [POVM.basis_effect] using (POVM.basis (ι := P.Ω)).sum_effect
  }
  refProb := P.refProb
  refProb_nonneg := P.refProb_nonneg
  refProb_le_one := P.refProb_le_one

end SMPStarProtocol

/-- The entanglement-assisted `ε`-SMP complexity `SMP*_{μ,ε}(f)` (`main.tex:506`). -/
noncomputable def smpStarComplexity {n : ℕ} (f : BitString n → BitString n → Bool)
    (μ : PMF (BitString n × BitString n)) (ε : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ P : SMPStarProtocol f, P.IsCorrect μ ε ∧ P.cost = c }

/-- The feasible cost set for `smpStarComplexity` is nonempty whenever `0 ≤ ε`. -/
theorem smpStarComplexity_set_nonempty {n : ℕ} (f : BitString n → BitString n → Bool)
    (μ : PMF (BitString n × BitString n)) {ε : ℝ} (hε : 0 ≤ ε) :
    ({ c : ℝ | ∃ P : SMPStarProtocol f, P.IsCorrect μ ε ∧ P.cost = c }).Nonempty := by
  refine ⟨(SMPStarProtocol.trivial f).cost, SMPStarProtocol.trivial f, ?_, rfl⟩
  rw [SMPStarProtocol.IsCorrect, SMPStarProtocol.trivial_winProb]
  linarith

/-- The feasible cost set for `smpStarComplexity` is bounded below by `0`. -/
theorem smpStarComplexity_set_bddBelow {n : ℕ} (f : BitString n → BitString n → Bool)
    (μ : PMF (BitString n × BitString n)) (ε : ℝ) :
    BddBelow { c : ℝ | ∃ P : SMPStarProtocol f, P.IsCorrect μ ε ∧ P.cost = c } :=
  ⟨0, by rintro c ⟨P, -, rfl⟩; exact P.cost_nonneg⟩

/-- Any `ε`-correct `SMP*` protocol upper bounds `SMP*_{μ,ε}(f)`. -/
theorem smpStarComplexity_le_cost {n : ℕ} {f : BitString n → BitString n → Bool}
    {μ : PMF (BitString n × BitString n)} {ε : ℝ}
    (P : SMPStarProtocol f) (hP : P.IsCorrect μ ε) :
    smpStarComplexity f μ ε ≤ P.cost :=
  csInf_le (smpStarComplexity_set_bddBelow f μ ε) ⟨P, hP, rfl⟩

/-- `SMP*_{μ,ε}(f)` is antitone in the allowed error `ε`. -/
theorem smpStarComplexity_antitone {n : ℕ} (f : BitString n → BitString n → Bool)
    (μ : PMF (BitString n × BitString n)) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) :
    smpStarComplexity f μ ε₂ ≤ smpStarComplexity f μ ε₁ := by
  refine le_csInf (smpStarComplexity_set_nonempty f μ hε₁) ?_
  rintro c ⟨P, hP, rfl⟩
  exact smpStarComplexity_le_cost P (by dsimp [SMPStarProtocol.IsCorrect] at hP ⊢; linarith)

/-! ### One-way entanglement-assisted classical protocols (`R1*_{A→B}` and `R1*_{B→A}`) -/

/-- A one-way entanglement-assisted classical protocol from Alice to Bob (`R1*_{A→B}`,
`main.tex:533–536`): Alice sends a classical message `m_A ∈ M_A` obtained by measuring her share
of `σ_{AB}`, and Bob measures his share depending on `(m_A, y)` to output a bit. -/
structure OneWayABProtocol {n : ℕ} (f : BitString n → BitString n → Bool) where
  /-- Basis index type of Alice's share. -/
  ιA : Type
  /-- `Fintype` instance for `ιA`. -/
  [fintypeA : Fintype ιA]
  /-- `DecidableEq` instance for `ιA`. -/
  [decEqA : DecidableEq ιA]
  [nonemptyA : Nonempty ιA]
  /-- Basis index type of Bob's share. -/
  ιB : Type
  /-- `Fintype` instance for `ιB`. -/
  [fintypeB : Fintype ιB]
  /-- `DecidableEq` instance for `ιB`. -/
  [decEqB : DecidableEq ιB]
  [nonemptyB : Nonempty ιB]
  /-- Alice's finite nonempty classical message alphabet. -/
  M_A : Type
  /-- `Fintype` instance for `M_A`. -/
  [fintypeMA : Fintype M_A]
  /-- `DecidableEq` instance for `M_A`. -/
  [decEqMA : DecidableEq M_A]
  [nonemptyMA : Nonempty M_A]
  /-- Shared bipartite quantum resource state `σ_{AB}`. -/
  state : Matrix (ιA × ιB) (ιA × ιB) ℂ
  /-- The shared state is a density matrix. -/
  isDensityMatrix : IsDensityMatrix state
  /-- Alice's local POVM producing her message `m_A`. -/
  alicePOVM : BitString n → POVM M_A ιA
  /-- Bob's local two-outcome POVM outputting a bit given `(m_A, y)`. -/
  bobPOVM : M_A → BitString n → POVM Bool ιB

namespace OneWayABProtocol

variable {n : ℕ} {f : BitString n → BitString n → Bool}

instance instFintypeA (P : OneWayABProtocol f) : Fintype P.ιA := P.fintypeA
instance instDecEqA (P : OneWayABProtocol f) : DecidableEq P.ιA := P.decEqA
instance instNonemptyA (P : OneWayABProtocol f) : Nonempty P.ιA := P.nonemptyA
instance instFintypeB (P : OneWayABProtocol f) : Fintype P.ιB := P.fintypeB
instance instDecEqB (P : OneWayABProtocol f) : DecidableEq P.ιB := P.decEqB
instance instNonemptyB (P : OneWayABProtocol f) : Nonempty P.ιB := P.nonemptyB
instance instFintypeMA (P : OneWayABProtocol f) : Fintype P.M_A := P.fintypeMA
instance instDecEqMA (P : OneWayABProtocol f) : DecidableEq P.M_A := P.decEqMA
instance instNonemptyMA (P : OneWayABProtocol f) : Nonempty P.M_A := P.nonemptyMA

/-- Success probability on input `(x, y)`. -/
noncomputable def successProbAt (P : OneWayABProtocol f) (x y : BitString n) : ℝ :=
  ∑ mA : P.M_A, (((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM mA y).effect (f x y)) * P.state).trace.re

/-- Average winning probability under input distribution `μ`. -/
noncomputable def winProb (P : OneWayABProtocol f) (μ : PMF (BitString n × BitString n)) : ℝ :=
  ∑ xy : BitString n × BitString n, (μ xy).toReal * P.successProbAt xy.1 xy.2

/-- A one-way `A → B` protocol is `ε`-correct on `μ` if `Pr[output = f(x, y)] ≥ 1 - ε`. -/
def IsCorrect (P : OneWayABProtocol f) (μ : PMF (BitString n × BitString n)) (ε : ℝ) : Prop :=
  1 - ε ≤ P.winProb μ

/-- Communication cost `log₂ |M_A|` in bits. -/
noncomputable def cost (P : OneWayABProtocol f) : ℝ :=
  Real.logb 2 (Fintype.card P.M_A)

/-- Communication cost is nonnegative. -/
theorem cost_nonneg (P : OneWayABProtocol f) : 0 ≤ P.cost := by
  unfold cost
  have hA : (1 : ℝ) ≤ Fintype.card P.M_A := by exact_mod_cast Fintype.card_pos (α := P.M_A)
  exact Real.logb_nonneg one_lt_two hA

/-- Turn an `SMP*` protocol into a one-way `A → B` protocol with the same winning probability by
having Bob perform his measurement and simulate the referee locally (`main.tex:541–542`). -/
@[expose] noncomputable def ofSMPStar (P : SMPStarProtocol f) : OneWayABProtocol f where
  ιA := P.ιA
  ιB := P.ιB
  M_A := P.M_A
  state := P.state
  isDensityMatrix := P.isDensityMatrix
  alicePOVM := P.alicePOVM
  bobPOVM mA y := {
    effect b := ∑ mB : P.M_B,
      ((if b then P.refProb mA mB else 1 - P.refProb mA mB : ℝ) : ℂ) • (P.bobPOVM y).effect mB
    posSemidef b := Matrix.posSemidef_sum _ fun mB _ => by
      have hw : 0 ≤ if b then P.refProb mA mB else 1 - P.refProb mA mB := by
        split_ifs
        · exact P.refProb_nonneg mA mB
        · linarith [P.refProb_le_one mA mB]
      exact posSemidef_ofReal_smul ((P.bobPOVM y).posSemidef mB) hw
    sum_effect := by
      rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
      have hterm (mB : P.M_B) :
          ((P.refProb mA mB : ℝ) : ℂ) • (P.bobPOVM y).effect mB +
            ((1 - P.refProb mA mB : ℝ) : ℂ) • (P.bobPOVM y).effect mB =
          (P.bobPOVM y).effect mB := by
        rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]
      simp only [↓reduceIte, Bool.false_eq_true]
      simp_rw [hterm]
      exact (P.bobPOVM y).sum_effect
  }

/-- `ofSMPStar` preserves the winning probability identically. -/
theorem ofSMPStar_winProb (P : SMPStarProtocol f) (μ : PMF (BitString n × BitString n)) :
    (ofSMPStar P).winProb μ = P.winProb μ := by
  refine Finset.sum_congr rfl fun xy _ => ?_
  congr 1
  dsimp only [successProbAt, SMPStarProtocol.successProbAt, SMPStarProtocol.msgProb, ofSMPStar]
  refine Finset.sum_congr rfl fun mA _ => ?_
  change (((P.alicePOVM xy.1).effect mA ⊗ₖ
      (∑ mB : P.M_B, ((if f xy.1 xy.2 then P.refProb mA mB else 1 - P.refProb mA mB : ℝ) : ℂ) •
        (P.bobPOVM xy.2).effect mB)) * P.state).trace.re = _
  have hkr : (P.alicePOVM xy.1).effect mA ⊗ₖ
      (∑ mB : P.M_B, ((if f xy.1 xy.2 then P.refProb mA mB else 1 - P.refProb mA mB : ℝ) : ℂ) •
        (P.bobPOVM xy.2).effect mB) =
      ∑ mB : P.M_B, ((if f xy.1 xy.2 then P.refProb mA mB else 1 - P.refProb mA mB : ℝ) : ℂ) •
        ((P.alicePOVM xy.1).effect mA ⊗ₖ (P.bobPOVM xy.2).effect mB) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun mB _ => ?_
    ring
  rw [hkr, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun mB _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

end OneWayABProtocol

/-- A one-way entanglement-assisted classical protocol from Bob to Alice (`R1*_{B→A}`,
`main.tex:534–536`), defined symmetrically as a one-way `A → B` protocol for the swapped
function `fun y x ↦ f x y`. -/
abbrev OneWayBAProtocol {n : ℕ} (f : BitString n → BitString n → Bool) :=
  OneWayABProtocol (fun y x => f x y)

/-- Swap the two inputs of a distribution `μ`. -/
noncomputable def swapInputDist {n : ℕ} (μ : PMF (BitString n × BitString n)) :
    PMF (BitString n × BitString n) :=
  μ.map Prod.swap

/-- Swap Alice and Bob in an `SMP*` protocol to obtain an `SMP*` protocol for `fun y x ↦ f x y`. -/
@[expose] noncomputable def SMPStarProtocol.swap {n : ℕ} {f : BitString n → BitString n → Bool}
    (P : SMPStarProtocol f) : SMPStarProtocol (fun y x => f x y) where
  ιA := P.ιB
  ιB := P.ιA
  M_A := P.M_B
  M_B := P.M_A
  state := Matrix.reindex (Equiv.prodComm P.ιA P.ιB) (Equiv.prodComm P.ιA P.ιB) P.state
  isDensityMatrix := isDensityMatrix_reindex P.isDensityMatrix (Equiv.prodComm P.ιA P.ιB)
  alicePOVM := P.bobPOVM
  bobPOVM := P.alicePOVM
  refProb mB mA := P.refProb mA mB
  refProb_nonneg mB mA := P.refProb_nonneg mA mB
  refProb_le_one mB mA := P.refProb_le_one mA mB

/-- Swapping Alice and Bob preserves the winning probability under the swapped distribution. -/
theorem SMPStarProtocol.swap_winProb {n : ℕ} {f : BitString n → BitString n → Bool}
    (P : SMPStarProtocol f) (μ : PMF (BitString n × BitString n)) :
    P.swap.winProb (swapInputDist μ) = P.winProb μ := by
  have hmsg (x y : BitString n) (mA : P.M_A) (mB : P.M_B) :
      P.swap.msgProb y x mB mA = P.msgProb x y mA mB := by
    dsimp only [SMPStarProtocol.msgProb, SMPStarProtocol.swap]
    let e : P.ιA × P.ιB ≃ P.ιB × P.ιA := Equiv.prodComm P.ιA P.ιB
    have hkr : (P.bobPOVM y).effect mB ⊗ₖ (P.alicePOVM x).effect mA =
        Matrix.reindex e e ((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB) := by
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      simp [e, Matrix.kroneckerMap_apply, mul_comm]
    rw [hkr]
    have hmul : Matrix.reindex e e ((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB) *
        Matrix.reindex e e P.state =
        Matrix.reindex e e (((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB) * P.state) :=
      (Matrix.reindexAlgEquiv ℂ ℂ e).map_mul _ _ |>.symm
    rw [hmul]
    congr 1
    rw [Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp
      (fun p => (((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB) * P.state) p p)
  have hat (x y : BitString n) : P.swap.successProbAt y x = P.successProbAt x y := by
    dsimp only [SMPStarProtocol.successProbAt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mA _ => Finset.sum_congr rfl fun mB _ => ?_
    rw [hmsg x y mA mB]
    rfl
  dsimp only [SMPStarProtocol.winProb, swapInputDist]
  have hmap (yx : BitString n × BitString n) : (μ.map Prod.swap) yx = μ yx.swap := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single yx.swap]
    · simp
    · intro ab _ hab
      have hne : yx ≠ ab.swap := fun h => hab (by rw [h, Prod.swap_swap])
      simp [hne]
    · simp
  simp_rw [hmap]
  rw [← (Equiv.prodComm (BitString n) (BitString n)).sum_comp]
  refine Finset.sum_congr rfl fun xy _ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap, hat]

/-- One-way `A → B` entanglement-assisted complexity `R1*_{μ,ε,A→B}(f)` (`main.tex:533`). -/
noncomputable def oneWayABComplexity {n : ℕ} (f : BitString n → BitString n → Bool)
    (μ : PMF (BitString n × BitString n)) (ε : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ P : OneWayABProtocol f, P.IsCorrect μ ε ∧ P.cost = c }

/-- One-way `B → A` entanglement-assisted complexity `R1*_{μ,ε,B→A}(f)` (`main.tex:534`). -/
noncomputable def oneWayBAComplexity {n : ℕ} (f : BitString n → BitString n → Bool)
    (μ : PMF (BitString n × BitString n)) (ε : ℝ) : ℝ :=
  oneWayABComplexity (fun y x => f x y) (swapInputDist μ) ε

/-- **Eq. `eq:SMPandR`** (`main.tex:539`): `R1*_{μ,ε,A→B}(f) + R1*_{μ,ε,B→A}(f) ≤ SMP*_{μ,ε}(f)`. -/
theorem oneWayABComplexity_add_oneWayBAComplexity_le_smpStarComplexity
    {n : ℕ} (f : BitString n → BitString n → Bool)
    (μ : PMF (BitString n × BitString n)) {ε : ℝ} (hε : 0 ≤ ε) :
    oneWayABComplexity f μ ε + oneWayBAComplexity f μ ε ≤ smpStarComplexity f μ ε := by
  have hbddA : BddBelow { c : ℝ | ∃ P : OneWayABProtocol f, P.IsCorrect μ ε ∧ P.cost = c } :=
    ⟨0, by rintro c ⟨P, -, rfl⟩; exact P.cost_nonneg⟩
  have hbddB : BddBelow { c : ℝ | ∃ P : OneWayBAProtocol f,
      P.IsCorrect (swapInputDist μ) ε ∧ P.cost = c } :=
    ⟨0, by rintro c ⟨P, -, rfl⟩; exact P.cost_nonneg⟩
  refine le_csInf (smpStarComplexity_set_nonempty f μ hε) ?_
  rintro c ⟨P, hP, rfl⟩
  have hA : oneWayABComplexity f μ ε ≤ Real.logb 2 (Fintype.card P.M_A) := by
    refine csInf_le hbddA ⟨OneWayABProtocol.ofSMPStar P, ?_, rfl⟩
    rw [OneWayABProtocol.IsCorrect, OneWayABProtocol.ofSMPStar_winProb]
    exact hP
  have hB : oneWayBAComplexity f μ ε ≤ Real.logb 2 (Fintype.card P.M_B) := by
    refine csInf_le hbddB ⟨OneWayABProtocol.ofSMPStar P.swap, ?_, rfl⟩
    rw [OneWayABProtocol.IsCorrect, OneWayABProtocol.ofSMPStar_winProb, P.swap_winProb]
    exact hP
  exact add_le_add hA hB

/-! ### Unconditional inner-product lower bound under standard Lean axioms (`main.tex:546`) -/

/-- Quadratic Cauchy–Schwarz inequality for positive semidefinite tensor traces: for any
`σ ≥ 0` on `ιA × ιB`, `E ≥ 0` on `ιA`, and Hermitian `A` on `ιB`,
`(Re Tr((E ⊗ A) σ))² ≤ Re Tr((E ⊗ 1) σ) · Re Tr((E ⊗ A²) σ)`. -/
private theorem sq_re_trace_kronecker_le {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιB]
    {σ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hσ : σ.PosSemidef)
    {E : Matrix ιA ιA ℂ} (hE : E.PosSemidef)
    {A : Matrix ιB ιB ℂ} (hA : A.IsHermitian) :
    ((E ⊗ₖ A * σ).trace.re) ^ 2 ≤
      (E ⊗ₖ (1 : Matrix ιB ιB ℂ) * σ).trace.re * (E ⊗ₖ (A * A) * σ).trace.re := by
  let a : ℝ := (E ⊗ₖ (1 : Matrix ιB ιB ℂ) * σ).trace.re
  let b : ℝ := (E ⊗ₖ A * σ).trace.re
  let c : ℝ := (E ⊗ₖ (A * A) * σ).trace.re
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c := by
    intro t
    let B : Matrix ιB ιB ℂ := A - (t : ℂ) • (1 : Matrix ιB ιB ℂ)
    have hB_herm : Bᴴ = B := by
      dsimp only [B]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hA.eq, Complex.star_def, Complex.conj_ofReal]
    have hBB : Bᴴ * B = A * A - (2 * t : ℂ) • A + (t ^ 2 : ℂ) • (1 : Matrix ιB ιB ℂ) := by
      rw [hB_herm]
      dsimp only [B]
      ext i j
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    have hpsd : (E ⊗ₖ (Bᴴ * B)).PosSemidef :=
      hE.kronecker (Matrix.posSemidef_conjTranspose_mul_self B)
    have hnn := re_trace_mul_nonneg hpsd hσ
    have hexp : E ⊗ₖ (Bᴴ * B) = E ⊗ₖ (A * A) - (2 * t : ℂ) • (E ⊗ₖ A) +
        (t ^ 2 : ℂ) • (E ⊗ₖ (1 : Matrix ιB ιB ℂ)) := by
      rw [hBB]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [hexp, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Complex.add_re, Complex.sub_re, smul_eq_mul, smul_eq_mul] at hnn
    have hre1 : ((2 * (t : ℂ)) * (E ⊗ₖ A * σ).trace).re = 2 * t * b := by
      have : (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre2 : ((t : ℂ) ^ 2 * (E ⊗ₖ (1 : Matrix ιB ιB ℂ) * σ).trace).re = t ^ 2 * a := by
      have : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre1, hre2] at hnn
    linarith
  have ha : 0 ≤ a := re_trace_mul_nonneg (hE.kronecker Matrix.PosSemidef.one) hσ
  change b ^ 2 ≤ a * c
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hb
      have h1 := hquad ((c + 1) / (2 * b))
      rw [ha0, zero_mul, zero_sub] at h1
      have hcancel : 2 * b * ((c + 1) / (2 * b)) = c + 1 := by
        field_simp [hb]
      linarith
    rw [ha0, hb0]
    norm_num
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 := hquad (b / a)
    have hmul := mul_nonneg hapos.le h1
    have hsimp : a * (a * (b / a) ^ 2 - 2 * b * (b / a) + c) = a * c - b ^ 2 := by
      field_simp [ha0]
      ring
    linarith

/-- Fourier-averaged Bob observable `A(m, x) = 2^(-n) ∑_y (-1)^{x · y} O(m, y)`. -/
private noncomputable def ipFourierObs {n : ℕ}
    (P : OneWayABProtocol (innerProduct n)) (m : P.M_A) (x : BitString n) :
    Matrix P.ιB P.ιB ℂ :=
  ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) •
    ∑ y : BitString n, (signVal (x ⬝ᵥ y) : ℂ) • (P.bobPOVM m y).observable

private theorem ipFourierObs_isHermitian {n : ℕ}
    (P : OneWayABProtocol (innerProduct n)) (m : P.M_A) (x : BitString n) :
    (ipFourierObs P m x).IsHermitian := by
  dsimp only [ipFourierObs]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    ((P.bobPOVM m y).isHermitian_observable).eq]

private theorem ipFourierObs_sq_sum_le_one {n : ℕ}
    (P : OneWayABProtocol (innerProduct n)) (m : P.M_A) :
    ((1 : Matrix P.ιB P.ιB ℂ) -
      ∑ x : BitString n, ipFourierObs P m x * ipFourierObs P m x).PosSemidef := by
  let cN : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hsum_sq : ∑ x : BitString n, ipFourierObs P m x * ipFourierObs P m x =
      (cN : ℂ) • ∑ y : BitString n, (P.bobPOVM m y).observable * (P.bobPOVM m y).observable := by
    have hterm (x : BitString n) : ipFourierObs P m x * ipFourierObs P m x =
        ((cN * cN : ℝ) : ℂ) •
          ∑ y : BitString n, ∑ y' : BitString n,
            ((signVal (x ⬝ᵥ y) * signVal (x ⬝ᵥ y') : ℝ) : ℂ) •
              ((P.bobPOVM m y).observable * (P.bobPOVM m y').observable) := by
      dsimp only [ipFourierObs, cN]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      · push_cast; rfl
      · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        push_cast; rfl
    simp_rw [hterm, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ y : BitString n, ∑ x : BitString n, ∑ y' : BitString n,
          ((signVal (x ⬝ᵥ y) * signVal (x ⬝ᵥ y') : ℝ) : ℂ) •
            ((P.bobPOVM m y).observable * (P.bobPOVM m y').observable)) =
        ∑ y : BitString n, ∑ y' : BitString n,
          ((∑ x : BitString n, signVal (x ⬝ᵥ y) * signVal (x ⬝ᵥ y') : ℝ) : ℂ) •
            ((P.bobPOVM m y).observable * (P.bobPOVM m y').observable) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_smul]
    rw [hswap]
    have horth (y y' : BitString n) :
        ∑ x : BitString n, signVal (x ⬝ᵥ y) * signVal (x ⬝ᵥ y') =
          if y = y' then (2 : ℝ) ^ n else 0 := by
      have h := sum_signVal_dotProduct_mul_signVal_dotProduct y y'
      simp only [Fintype.card_fin] at h
      rw [← h]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dotProduct_comm x y, dotProduct_comm x y']
    simp_rw [horth]
    have hcollapse (y : BitString n) :
        ∑ y' : BitString n, (((if y = y' then (2 : ℝ) ^ n else 0 : ℝ) : ℂ) •
          ((P.bobPOVM m y).observable * (P.bobPOVM m y').observable)) =
        (((2 : ℝ) ^ n : ℝ) : ℂ) • ((P.bobPOVM m y).observable * (P.bobPOVM m y).observable) := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [Ne.symm hy']
      · simp
    simp_rw [hcollapse, ← Finset.smul_sum, smul_smul]
    congr 1
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp only [cN]
    field_simp [hpow]
  rw [hsum_sq]
  have h1 : (1 : Matrix P.ιB P.ιB ℂ) =
      (cN : ℂ) • ∑ _y : BitString n, (1 : Matrix P.ιB P.ιB ℂ) := by
    rw [Finset.sum_const, Finset.card_univ, BitString.card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hmul : cN * (2 : ℝ) ^ n = 1 := by dsimp only [cN]; exact inv_mul_cancel₀ hpow
    rw [show ((2 ^ n : ℕ) : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_smul]
  rw [h1, ← smul_sub, ← Finset.sum_sub_distrib]
  exact posSemidef_ofReal_smul
    (Matrix.posSemidef_sum _ fun y _ => (P.bobPOVM m y).posSemidef_one_sub_observable_mul_self)
    (by dsimp only [cN]; positivity)

private theorem oneWayAB_bias_eq_ipFourierObs {n : ℕ}
    (P : OneWayABProtocol (innerProduct n)) :
    2 * P.winProb (uniformInputDist n) - 1 =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, ∑ m : P.M_A,
        (((P.alicePOVM x).effect m ⊗ₖ ipFourierObs P m x) * P.state).trace.re := by
  have heffect_eq (m : P.M_A) (y : BitString n) (b : Bool) :
      (P.bobPOVM m y).effect b =
        (2⁻¹ : ℂ) • ((1 : Matrix P.ιB P.ιB ℂ) + (signVal b : ℂ) • (P.bobPOVM m y).observable) := by
    have hsum := (P.bobPOVM m y).sum_effect
    rw [Fintype.sum_bool] at hsum
    cases b <;>
      simp only [POVM.observable, signVal_false, signVal_true, Complex.ofReal_one,
        Complex.ofReal_neg, one_smul, neg_smul, ← hsum] <;>
      ext i j <;> simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.neg_apply, smul_eq_mul] <;> ring
  have hwin_eq : P.winProb (uniformInputDist n) =
      ((2 : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹ *
        ∑ x : BitString n, ∑ y : BitString n, ∑ m : P.M_A,
          (((P.alicePOVM x).effect m ⊗ₖ (P.bobPOVM m y).effect (x ⬝ᵥ y)) * P.state).trace.re := by
    dsimp only [OneWayABProtocol.winProb, OneWayABProtocol.successProbAt, innerProduct]
    simp_rw [uniformInputDist_toReal, ← Finset.mul_sum, Fintype.sum_prod_type]
  have hterm (x y : BitString n) (m : P.M_A) :
      (((P.alicePOVM x).effect m ⊗ₖ (P.bobPOVM m y).effect (x ⬝ᵥ y)) * P.state).trace.re =
      2⁻¹ * (((P.alicePOVM x).effect m ⊗ₖ (1 : Matrix P.ιB P.ιB ℂ)) * P.state).trace.re +
      2⁻¹ * signVal (x ⬝ᵥ y) *
        (((P.alicePOVM x).effect m ⊗ₖ (P.bobPOVM m y).observable) * P.state).trace.re := by
    rw [heffect_eq]
    have hkr : (P.alicePOVM x).effect m ⊗ₖ
        ((2⁻¹ : ℂ) • ((1 : Matrix P.ιB P.ιB ℂ) +
          (signVal (x ⬝ᵥ y) : ℂ) • (P.bobPOVM m y).observable)) =
        (2⁻¹ : ℂ) • ((P.alicePOVM x).effect m ⊗ₖ (1 : Matrix P.ιB P.ιB ℂ)) +
        ((2⁻¹ * signVal (x ⬝ᵥ y) : ℝ) : ℂ) •
          ((P.alicePOVM x).effect m ⊗ₖ (P.bobPOVM m y).observable) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      ring
    rw [hkr, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      show (2⁻¹ : ℂ).re = 2⁻¹ by norm_num, show (2⁻¹ : ℂ).im = 0 by norm_num]
    ring
  rw [hwin_eq]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hconst : ∑ x : BitString n, ∑ y : BitString n, ∑ m : P.M_A,
      2⁻¹ * (((P.alicePOVM x).effect m ⊗ₖ (1 : Matrix P.ιB P.ιB ℂ)) * P.state).trace.re =
      2⁻¹ * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
    have hinner (x : BitString n) :
        ∑ m : P.M_A, (((P.alicePOVM x).effect m ⊗ₖ (1 : Matrix P.ιB P.ιB ℂ)) *
          P.state).trace.re = 1 := by
      have hkr : ∑ m : P.M_A, (P.alicePOVM x).effect m ⊗ₖ (1 : Matrix P.ιB P.ιB ℂ) = 1 := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
        have h := congrFun (congrFun (P.alicePOVM x).sum_effect i₁) i₂
        rw [Matrix.sum_apply] at h
        rw [h]
        simp only [Matrix.one_apply, Prod.ext_iff]
        by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hkr, Matrix.one_mul,
        isDensityMatrix_re_trace_eq_one P.isDensityMatrix]
    simp_rw [← Finset.mul_sum, hinner, Finset.sum_const, Finset.card_univ, BitString.card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hlin : ∑ x : BitString n, ∑ y : BitString n, ∑ m : P.M_A,
      2⁻¹ * signVal (x ⬝ᵥ y) *
        (((P.alicePOVM x).effect m ⊗ₖ (P.bobPOVM m y).observable) * P.state).trace.re =
      2⁻¹ * (2 : ℝ) ^ n * ∑ x : BitString n, ∑ m : P.M_A,
        (((P.alicePOVM x).effect m ⊗ₖ ipFourierObs P m x) * P.state).trace.re := by
    have hA_trace (x : BitString n) (m : P.M_A) :
        (((P.alicePOVM x).effect m ⊗ₖ ipFourierObs P m x) * P.state).trace.re =
        ((2 : ℝ) ^ n)⁻¹ * ∑ y : BitString n,
          signVal (x ⬝ᵥ y) *
            (((P.alicePOVM x).effect m ⊗ₖ (P.bobPOVM m y).observable) * P.state).trace.re := by
      have hkr : (P.alicePOVM x).effect m ⊗ₖ ipFourierObs P m x =
          ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • ∑ y : BitString n,
            (signVal (x ⬝ᵥ y) : ℂ) • ((P.alicePOVM x).effect m ⊗ₖ (P.bobPOVM m y).observable) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [ipFourierObs, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.sum_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [hkr, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc ∑ x : BitString n, ∑ y : BitString n, ∑ m : P.M_A,
            2⁻¹ * signVal (x ⬝ᵥ y) *
              (((P.alicePOVM x).effect m ⊗ₖ (P.bobPOVM m y).observable) * P.state).trace.re
        = ∑ x : BitString n, ∑ m : P.M_A, ∑ y : BitString n,
            2⁻¹ * (signVal (x ⬝ᵥ y) *
              (((P.alicePOVM x).effect m ⊗ₖ (P.bobPOVM m y).observable) * P.state).trace.re) :=
          Finset.sum_congr rfl fun x _ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => by ring
      _ = 2⁻¹ * (2 : ℝ) ^ n * ∑ x : BitString n, ∑ m : P.M_A,
            (((P.alicePOVM x).effect m ⊗ₖ ipFourierObs P m x) * P.state).trace.re := by
          simp_rw [hA_trace, ← Finset.mul_sum]
          field_simp [hpow]
  rw [hconst, hlin]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpow]
  ring

/-- **Unconditional one-way entanglement-assisted lower bound for inner product**: any one-way
`A → B` protocol computing `IP_n` with error `ε < 1/2` over the uniform distribution satisfies
`n + 2 log₂(1 - 2ε) ≤ log₂ |M_A|` (hence also `n/2 + log₂(1 - 2ε) ≤ log₂ |M_A|`). -/
theorem oneWayAB_innerProduct_cost_lower_bound {n : ℕ}
    (P : OneWayABProtocol (innerProduct n)) {ε : ℝ} (hε : ε < 1 / 2)
    (hcorr : P.IsCorrect (uniformInputDist n) ε) :
    (n : ℝ) + 2 * Real.logb 2 (1 - 2 * ε) ≤ P.cost := by
  let a : BitString n × P.M_A → ℝ := fun xm =>
    (((P.alicePOVM xm.1).effect xm.2 ⊗ₖ (1 : Matrix P.ιB P.ιB ℂ)) * P.state).trace.re
  let b : BitString n × P.M_A → ℝ := fun xm =>
    (((P.alicePOVM xm.1).effect xm.2 ⊗ₖ ipFourierObs P xm.2 xm.1) * P.state).trace.re
  let c : BitString n × P.M_A → ℝ := fun xm =>
    (((P.alicePOVM xm.1).effect xm.2 ⊗ₖ
      (ipFourierObs P xm.2 xm.1 * ipFourierObs P xm.2 xm.1)) * P.state).trace.re
  have ha_nn (xm : BitString n × P.M_A) : 0 ≤ a xm :=
    re_trace_mul_nonneg (((P.alicePOVM xm.1).posSemidef xm.2).kronecker Matrix.PosSemidef.one)
      P.isDensityMatrix.posSemidef
  have hc_nn (xm : BitString n × P.M_A) : 0 ≤ c xm := by
    have hAsq : (ipFourierObs P xm.2 xm.1 * ipFourierObs P xm.2 xm.1).PosSemidef := by
      have hH := (ipFourierObs_isHermitian P xm.2 xm.1).eq
      simpa only [hH] using Matrix.posSemidef_conjTranspose_mul_self (ipFourierObs P xm.2 xm.1)
    exact re_trace_mul_nonneg (((P.alicePOVM xm.1).posSemidef xm.2).kronecker hAsq)
      P.isDensityMatrix.posSemidef
  have hble (xm : BitString n × P.M_A) : b xm ≤ Real.sqrt (a xm) * Real.sqrt (c xm) := by
    have hsq := sq_re_trace_kronecker_le P.isDensityMatrix.posSemidef
      ((P.alicePOVM xm.1).posSemidef xm.2) (ipFourierObs_isHermitian P xm.2 xm.1)
    have hsqrt : Real.sqrt (a xm) * Real.sqrt (c xm) = Real.sqrt (a xm * c xm) :=
      (Real.sqrt_mul (ha_nn xm) (c xm)).symm
    rw [hsqrt]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  have hsum_a : ∑ xm : BitString n × P.M_A, a xm = (2 : ℝ) ^ n := by
    rw [Fintype.sum_prod_type]
    have hinner (x : BitString n) : ∑ m : P.M_A, a (x, m) = 1 := by
      have hkr : ∑ m : P.M_A, (P.alicePOVM x).effect m ⊗ₖ (1 : Matrix P.ιB P.ιB ℂ) = 1 := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
        have h := congrFun (congrFun (P.alicePOVM x).sum_effect i₁) i₂
        rw [Matrix.sum_apply] at h
        rw [h]
        simp only [Matrix.one_apply, Prod.ext_iff]
        by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
      dsimp only [a]
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hkr, Matrix.one_mul,
        isDensityMatrix_re_trace_eq_one P.isDensityMatrix]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  have hsum_c : ∑ xm : BitString n × P.M_A, c xm ≤ Fintype.card P.M_A := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ m : P.M_A, ∑ x : BitString n, c (x, m)
        ≤ ∑ _m : P.M_A, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          calc ∑ x : BitString n, c (x, m)
              ≤ ∑ x : BitString n,
                  (((1 : Matrix P.ιA P.ιA ℂ) ⊗ₖ
                    (ipFourierObs P m x * ipFourierObs P m x)) * P.state).trace.re := by
                refine Finset.sum_le_sum fun x _ => ?_
                have hAsq : (ipFourierObs P m x * ipFourierObs P m x).PosSemidef := by
                  have hH := (ipFourierObs_isHermitian P m x).eq
                  simpa only [hH] using
                    Matrix.posSemidef_conjTranspose_mul_self (ipFourierObs P m x)
                have hsub :
                    (1 : Matrix P.ιA P.ιA ℂ) ⊗ₖ (ipFourierObs P m x * ipFourierObs P m x) -
                      (P.alicePOVM x).effect m ⊗ₖ (ipFourierObs P m x * ipFourierObs P m x) =
                    (1 - (P.alicePOVM x).effect m) ⊗ₖ
                      (ipFourierObs P m x * ipFourierObs P m x) := by
                  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
                  simp [Matrix.kroneckerMap_apply, sub_mul]
                exact re_trace_mul_le_of_sub_posSemidef
                  (hsub ▸ (posSemidef_one_sub_effect (P.alicePOVM x) m).kronecker hAsq)
                  P.isDensityMatrix.posSemidef
            _ = (((1 : Matrix P.ιA P.ιA ℂ) ⊗ₖ
                  (∑ x : BitString n, ipFourierObs P m x * ipFourierObs P m x)) *
                  P.state).trace.re := by
                have hkr : ∑ x : BitString n,
                      (1 : Matrix P.ιA P.ιA ℂ) ⊗ₖ (ipFourierObs P m x * ipFourierObs P m x) =
                    (1 : Matrix P.ιA P.ιA ℂ) ⊗ₖ
                      (∑ x : BitString n, ipFourierObs P m x * ipFourierObs P m x) := by
                  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
                  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
                rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hkr]
            _ ≤ 1 := by
                have hsub : (1 : Matrix (P.ιA × P.ιB) (P.ιA × P.ιB) ℂ) -
                    (1 : Matrix P.ιA P.ιA ℂ) ⊗ₖ
                      (∑ x : BitString n, ipFourierObs P m x * ipFourierObs P m x) =
                    (1 : Matrix P.ιA P.ιA ℂ) ⊗ₖ
                      ((1 : Matrix P.ιB P.ιB ℂ) -
                        ∑ x : BitString n, ipFourierObs P m x * ipFourierObs P m x) := by
                  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
                  simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
                    Prod.ext_iff]
                  by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
                have hle := re_trace_mul_le_of_sub_posSemidef
                  (hsub ▸ Matrix.PosSemidef.one.kronecker (ipFourierObs_sq_sum_le_one P m))
                  P.isDensityMatrix.posSemidef
                rwa [Matrix.one_mul, isDensityMatrix_re_trace_eq_one P.isDensityMatrix] at hle
      _ = Fintype.card P.M_A := by simp
  have hbias_pos : 0 < 1 - 2 * ε := by linarith
  have hbias_le : 1 - 2 * ε ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ xm : BitString n × P.M_A, b xm := by
    have h1 : 1 - 2 * ε ≤ 2 * P.winProb (uniformInputDist n) - 1 := by
      dsimp [OneWayABProtocol.IsCorrect] at hcorr
      linarith
    rw [oneWayAB_bias_eq_ipFourierObs P] at h1
    rw [Fintype.sum_prod_type]
    exact h1
  have hsum_b_le : ∑ xm : BitString n × P.M_A, b xm ≤
      ∑ xm : BitString n × P.M_A, Real.sqrt (a xm) * Real.sqrt (c xm) :=
    Finset.sum_le_sum fun xm _ => hble xm
  have hcs : (∑ xm : BitString n × P.M_A, Real.sqrt (a xm) * Real.sqrt (c xm)) ^ 2 ≤
      (∑ xm : BitString n × P.M_A, a xm) * (∑ xm : BitString n × P.M_A, c xm) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun xm : BitString n × P.M_A => Real.sqrt (a xm))
      (fun xm : BitString n × P.M_A => Real.sqrt (c xm))
    simp_rw [Real.sq_sqrt (ha_nn _), Real.sq_sqrt (hc_nn _)] at h
    exact h
  have hsq_bound : (1 - 2 * ε) ^ 2 * (2 : ℝ) ^ n ≤ Fintype.card P.M_A := by
    have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hprod : (1 - 2 * ε) * (2 : ℝ) ^ n ≤
        ∑ xm : BitString n × P.M_A, Real.sqrt (a xm) * Real.sqrt (c xm) := by
      have h1 : (1 - 2 * ε) * (2 : ℝ) ^ n ≤ ∑ xm : BitString n × P.M_A, b xm := by
        have := mul_le_mul_of_nonneg_right hbias_le hpos_pow.le
        field_simp [hpos_pow.ne'] at this ⊢
        linarith
      exact h1.trans hsum_b_le
    have hsq1 : ((1 - 2 * ε) * (2 : ℝ) ^ n) ^ 2 ≤
        (2 : ℝ) ^ n * Fintype.card P.M_A := by
      calc ((1 - 2 * ε) * (2 : ℝ) ^ n) ^ 2
          ≤ (∑ xm : BitString n × P.M_A, Real.sqrt (a xm) * Real.sqrt (c xm)) ^ 2 :=
            sq_le_sq' (by linarith [mul_pos hbias_pos hpos_pow]) hprod
        _ ≤ (∑ xm : BitString n × P.M_A, a xm) * (∑ xm : BitString n × P.M_A, c xm) := hcs
        _ ≤ (2 : ℝ) ^ n * Fintype.card P.M_A := by
            rw [hsum_a]
            exact mul_le_mul_of_nonneg_left hsum_c hpos_pow.le
    rw [mul_pow, sq ((2 : ℝ) ^ n)] at hsq1
    nlinarith
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hsq_bound
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_two_pow] at hlog
  dsimp only [OneWayABProtocol.cost]
  norm_num at hlog
  linarith

/-- One-way `A → B` complexity bound `R1*_{u,ε,A→B}(IP_n) ≥ n + 2 log₂(1 - 2ε)`. -/
theorem oneWayABComplexity_innerProduct_lower_bound {n : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (n : ℝ) + 2 * Real.logb 2 (1 - 2 * ε) ≤
      oneWayABComplexity (innerProduct n) (uniformInputDist n) ε := by
  have hne : ({ c : ℝ | ∃ P : OneWayABProtocol (innerProduct n),
      P.IsCorrect (uniformInputDist n) ε ∧ P.cost = c }).Nonempty := by
    refine ⟨(OneWayABProtocol.ofSMPStar (SMPStarProtocol.trivial (innerProduct n))).cost,
      OneWayABProtocol.ofSMPStar (SMPStarProtocol.trivial (innerProduct n)), ?_, rfl⟩
    rw [OneWayABProtocol.IsCorrect, OneWayABProtocol.ofSMPStar_winProb,
      SMPStarProtocol.trivial_winProb]
    linarith
  refine le_csInf hne ?_
  rintro c ⟨P, hP, rfl⟩
  exact oneWayAB_innerProduct_cost_lower_bound P hε hP

/-- Half-strength one-way `A → B` complexity bound matching Eq. `eq:IPlowerbound` + `eq:1wayandR`
(`main.tex:516, 533`): `R1*_{u,ε,A→B}(IP_n) ≥ n/2 + log₂(1 - 2ε)`. -/
theorem oneWayABComplexity_innerProduct_half_lower_bound {n : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (n : ℝ) / 2 + Real.logb 2 (1 - 2 * ε) ≤
      oneWayABComplexity (innerProduct n) (uniformInputDist n) ε := by
  have hfull := oneWayABComplexity_innerProduct_lower_bound (n := n) hε0 hε
  have hne : ({ c : ℝ | ∃ P : OneWayABProtocol (innerProduct n),
      P.IsCorrect (uniformInputDist n) ε ∧ P.cost = c }).Nonempty := by
    refine ⟨(OneWayABProtocol.ofSMPStar (SMPStarProtocol.trivial (innerProduct n))).cost,
      OneWayABProtocol.ofSMPStar (SMPStarProtocol.trivial (innerProduct n)), ?_, rfl⟩
    rw [OneWayABProtocol.IsCorrect, OneWayABProtocol.ofSMPStar_winProb,
      SMPStarProtocol.trivial_winProb]
    linarith
  have hnn : 0 ≤ oneWayABComplexity (innerProduct n) (uniformInputDist n) ε :=
    le_csInf hne (by rintro c ⟨P, -, rfl⟩; exact P.cost_nonneg)
  linarith

/-- Symmetric one-way `B → A` complexity bound `R1*_{u,ε,B→A}(IP_n) ≥ n/2 + log₂(1 - 2ε)`. -/
theorem oneWayBAComplexity_innerProduct_half_lower_bound {n : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (n : ℝ) / 2 + Real.logb 2 (1 - 2 * ε) ≤
      oneWayBAComplexity (innerProduct n) (uniformInputDist n) ε := by
  have hfun : (fun y x => innerProduct n x y) = innerProduct n := by
    funext y x; exact innerProduct_comm n x y
  have hdist : swapInputDist (uniformInputDist n) = uniformInputDist n := by
    ext xy
    rw [swapInputDist, PMF.map_apply, tsum_fintype, Finset.sum_eq_single xy.swap]
    · simp [uniformInputDist_apply]
    · intro ab _ hab
      have hne : xy ≠ ab.swap := fun h => hab (by rw [h, Prod.swap_swap])
      simp [hne]
    · simp
  rw [oneWayBAComplexity, hfun, hdist]
  exact oneWayABComplexity_innerProduct_half_lower_bound hε0 hε

/-- **Boxed inner-product `SMP*` lower bound** (`main.tex:546`): for all `n` and `0 ≤ ε < 1/2`,
`SMP*_{u,ε}(IP_n) ≥ n + 2 log₂(1 - 2ε)`. Proved unconditionally under standard Lean axioms. -/
theorem smpStarComplexity_innerProduct_lower_bound {n : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (n : ℝ) + 2 * Real.logb 2 (1 - 2 * ε) ≤
      smpStarComplexity (innerProduct n) (uniformInputDist n) ε := by
  have hA := oneWayABComplexity_innerProduct_half_lower_bound (n := n) hε0 hε
  have hB := oneWayBAComplexity_innerProduct_half_lower_bound (n := n) hε0 hε
  have hsum := oneWayABComplexity_add_oneWayBAComplexity_le_smpStarComplexity
    (innerProduct n) (uniformInputDist n) hε0
  linarith

end Papers.arxiv_2608_16495
