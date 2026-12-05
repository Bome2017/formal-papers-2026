module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Hoa T. Vu, "Nearly Optimal Bounds
   for Computing Decision Tree Splits in Data Streams", arXiv:2604.20394,
   https://arxiv.org/abs/2604.20394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.Communication
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Randomized Communication Lower Bound for `INDEX` (Ablayev 1996)

Unconditional Lean 4 formalization of Lemma `lem:index` from `arXiv:2604.20394` (Section 3,
citing Ablayev 1996): any one-way randomized communication protocol solving `INDEX_n` with error
at most `δ ≤ 1/2` must send at least `(1 - h₂(δ)) * n` bits from Alice to Bob (and for `δ = 1/3`,
at least `n / 15` bits, i.e., `n ≤ 15 * s`).

The proof uses Yao's minimax averaging over the uniform input distribution on `{0, 1}^n × [n]`,
chain-rule subadditivity of conditional Shannon entropy, Fano's inequality
(`Cslib.Probability.PMF.conditionalEntropy_map_le_binEntropy_add_mul_logb`), concavity of binary
entropy (`Real.strictConcave_binEntropy`), and a direct reduction from one-pass randomized
streaming algorithms (`Cslib.Streaming.Randomized`) with Bob-dependent decoding.

## Main definitions

* `OneWayProtocol`: deterministic one-way protocol where Alice sends an `s`-bit message and Bob
  computes the answer from the message and his input.
* `OneWayRandomized`, `OneWayRandomized.errorProb`, `OneWayRandomized.Solves`: public-coin
  randomized one-way protocols and worst-case error probability.
* `indexFn`: the `INDEX_n` function `(z, i) ↦ z i`.

## Main results

* `OneWayProtocol.toProtocol_run`, `OneWayProtocol.toProtocol_depth_le`: embedding into
  `Cslib.Communication.Protocol` of depth at most `s + 1`.
* `index_oneWay_lower_bound`: for `0 ≤ δ ≤ 1 / 2`, any `s`-bit one-way randomized protocol
  solving `INDEX_n` with error `≤ δ` satisfies `(1 - Real.binEntropy δ / Real.log 2) * n ≤ s`.
* `index_oneWay_lower_bound_two_thirds`: Lemma `lem:index` (`δ = 1 / 3` gives `n ≤ 15 * s`).
* `streaming_space_lower_bound_of_index_reduction`: one-pass randomized streaming space lower
  bound from any `INDEX_n` stream reduction with Bob-dependent decoder.
-/

public section

namespace Papers.arxiv_2604_20394

open Cslib Cslib.Communication Cslib.Probability Cslib.Streaming Finset

/-! ### One-Way Communication Protocols -/

/-- A deterministic one-way communication protocol: Alice sends an `s`-bit message `alice x` to
Bob, who outputs `bob msg y`. -/
@[ext]
structure OneWayProtocol (X Y : Type*) (s : ℕ) (Z : Type*) where
  /-- Alice's `s`-bit encoding of her input. -/
  alice : X → BitString s
  /-- Bob's output function given Alice's message and Bob's input. -/
  bob : BitString s → Y → Z

/-- Output of a deterministic one-way protocol on inputs `(x, y)`. -/
def OneWayProtocol.run {X Y Z : Type*} {s : ℕ} (P : OneWayProtocol X Y s Z) (x : X) (y : Y) :
    Z :=
  P.bob (P.alice x) y

/-- Embed a Boolean-valued `OneWayProtocol` into `Cslib.Communication.Protocol`. -/
def OneWayProtocol.toProtocol {X Y : Type*} {s : ℕ} (P : OneWayProtocol X Y s Bool) :
    Protocol X Y Bool :=
  Protocol.aliceSend s P.alice fun msg ↦
    Protocol.bob (P.bob msg) (Protocol.output false) (Protocol.output true)

theorem OneWayProtocol.toProtocol_depth_le {X Y : Type*} {s : ℕ}
    (P : OneWayProtocol X Y s Bool) :
    P.toProtocol.depth ≤ s + 1 :=
  Protocol.depth_aliceSend_le fun _ ↦ by simp [Protocol.depth]

theorem OneWayProtocol.toProtocol_run {X Y : Type*} {s : ℕ} (P : OneWayProtocol X Y s Bool)
    (x : X) (y : Y) :
    P.toProtocol.run x y = P.run x y := by
  simp only [toProtocol, run, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output]
  cases P.bob (P.alice x) y <;> rfl

/-- Equivalence identifying `OneWayProtocol X Y s Z` with a product of function types. -/
def oneWayProtocolEquiv (X Y : Type*) (s : ℕ) (Z : Type*) :
    OneWayProtocol X Y s Z ≃ (X → BitString s) × (BitString s → Y → Z) where
  toFun P := (P.alice, P.bob)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A public-coin randomized one-way communication protocol sending `s` bits. -/
abbrev OneWayRandomized (X Y : Type*) (s : ℕ) (Z : Type*) : Type _ :=
  PMF (OneWayProtocol X Y s Z)

/-- Worst-case error probability of a randomized one-way protocol on input `(x, y)`. -/
noncomputable def OneWayRandomized.errorProb {X Y Z : Type*} {s : ℕ}
    (μ : OneWayRandomized X Y s Z) (f : X → Y → Z) (x : X) (y : Y) : ℝ :=
  (μ.toOuterMeasure {P | P.run x y ≠ f x y}).toReal

/-- `μ` computes `f` with worst-case error probability at most `δ`. -/
def OneWayRandomized.Solves {X Y Z : Type*} {s : ℕ}
    (μ : OneWayRandomized X Y s Z) (δ : ℝ) (f : X → Y → Z) : Prop :=
  ∀ x y, μ.errorProb f x y ≤ δ

/-- The `INDEX_n` function: Alice holds `z : BitString n`, Bob holds `i : Fin n`, and Bob must
output `z i`. -/
def indexFn (n : ℕ) (z : BitString n) (i : Fin n) : Bool :=
  z i

/-! ### Yao's Minimax Principle (Uniform Input Distribution) -/

/-- Uniform-input distributional error of a deterministic one-way protocol on finite inputs. -/
noncomputable def OneWayProtocol.uniformError {X Y Z : Type*} {s : ℕ}
    [Fintype X] [Fintype Y] [DecidableEq Z] (P : OneWayProtocol X Y s Z) (f : X → Y → Z) : ℝ :=
  ((Finset.univ.filter fun xy : X × Y ↦ P.run xy.1 xy.2 ≠ f xy.1 xy.2).card : ℝ) /
    (Fintype.card (X × Y) : ℝ)

/-- Yao's principle: if a randomized one-way protocol has worst-case error at most `δ` on finite
nonempty input domains `X, Y`, then there exists a deterministic one-way protocol whose error
under the uniform distribution on `X × Y` is at most `δ`. -/
theorem OneWayRandomized.Solves.exists_uniformError_le {X Y Z : Type*} {s : ℕ}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Finite Z] [DecidableEq Z]
    {μ : OneWayRandomized X Y s Z} {δ : ℝ} {f : X → Y → Z} (hsol : μ.Solves δ f) :
    ∃ P : OneWayProtocol X Y s Z, P.uniformError f ≤ δ := by
  classical
  have : Finite (OneWayProtocol X Y s Z) :=
    Finite.of_equiv _ (oneWayProtocolEquiv X Y s Z).symm
  let := Fintype.ofFinite (OneWayProtocol X Y s Z)
  have hcard_pos : (0 : ℝ) < Fintype.card (X × Y) := by exact_mod_cast Fintype.card_pos
  have havg : ∑ P : OneWayProtocol X Y s Z, (μ P).toReal * P.uniformError f ≤ δ := by
    have hrewrite : ∀ P : OneWayProtocol X Y s Z,
        P.uniformError f =
          (∑ xy : X × Y, if P.run xy.1 xy.2 ≠ f xy.1 xy.2 then (1 : ℝ) else 0) /
            (Fintype.card (X × Y) : ℝ) := by
      intro P
      simp only [OneWayProtocol.uniformError, Finset.sum_boole]
    have hlhs : ∑ P : OneWayProtocol X Y s Z, (μ P).toReal * P.uniformError f =
        (∑ xy : X × Y, μ.errorProb f xy.1 xy.2) / (Fintype.card (X × Y) : ℝ) := by
      simp_rw [hrewrite, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [OneWayRandomized.errorProb, PMF.toOuterMeasure_toReal_eq_sum_ite]
      rfl
    rw [hlhs, div_le_iff₀ hcard_pos]
    calc ∑ xy : X × Y, μ.errorProb f xy.1 xy.2
        ≤ ∑ _xy : X × Y, δ := Finset.sum_le_sum fun xy _ ↦ hsol xy.1 xy.2
      _ = (Fintype.card (X × Y) : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = δ * (Fintype.card (X × Y) : ℝ) := mul_comm _ _
  by_contra hno
  push Not at hno
  obtain ⟨P₀, hP₀⟩ := μ.support_nonempty
  have hP₀_pos : 0 < (μ P₀).toReal :=
    ENNReal.toReal_pos ((_root_.PMF.mem_support_iff μ P₀).mp hP₀) (μ.apply_ne_top P₀)
  have hstrict : δ < ∑ P : OneWayProtocol X Y s Z, (μ P).toReal * P.uniformError f := by
    have hsum1 : ∑ P : OneWayProtocol X Y s Z, (μ P).toReal * δ = δ := by
      rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    rw [← hsum1]
    refine Finset.sum_lt_sum (fun P _ ↦ mul_le_mul_of_nonneg_left (hno P).le ENNReal.toReal_nonneg)
      ⟨P₀, Finset.mem_univ P₀, mul_lt_mul_of_pos_left (hno P₀) hP₀_pos⟩
  linarith

/-! ### Conditional Entropy Subadditivity and Binary Entropy Helpers -/

/-- Chain-rule subadditivity of conditional Shannon entropy for `BitString n`:
`H(Z | obs) ≤ ∑ i : Fin n, H(Z_i | obs)`. -/
private theorem conditionalEntropy_bitString_le_sum {Ω Obs : Type*} [Finite Obs]
    (p : PMF Ω) (obs : Ω → Obs) :
    ∀ (n : ℕ) (Z : Ω → BitString n),
      PMF.conditionalEntropy (p.map fun ω ↦ (obs ω, Z ω)) ≤
        ∑ i : Fin n, PMF.conditionalEntropy (p.map fun ω ↦ (obs ω, Z ω i))
  | 0, Z => by
    have hle := PMF.conditionalEntropy_le_log_card (p.map fun ω ↦ (obs ω, Z ω))
    have hcard : Fintype.card (BitString 0) = 1 := by simp [BitString]
    rw [hcard, Nat.cast_one, Real.logb_one] at hle
    simpa using hle
  | n + 1, Z => by
    let head : Ω → Bool := fun ω ↦ Z ω 0
    let tail : Ω → BitString n := fun ω i ↦ Z ω i.succ
    let split : Obs × BitString (n + 1) ≃ (Obs × Bool) × BitString n :=
      { toFun := fun q ↦ ((q.1, q.2 0), fun i ↦ q.2 i.succ)
        invFun := fun q ↦ (q.1.1, Fin.cons q.1.2 q.2)
        left_inv := fun ⟨o, z⟩ ↦ Prod.ext rfl (funext fun i ↦ by cases i using Fin.cases <;> rfl)
        right_inv := fun ⟨⟨o, b⟩, t⟩ ↦ Prod.ext rfl (funext fun i ↦ by simp) }
    have hent_eq : PMF.entropy (p.map fun ω ↦ (obs ω, Z ω)) =
        PMF.entropy (p.map fun ω ↦ ((obs ω, head ω), tail ω)) := by
      have h := PMF.entropy_map_of_injective (p.map fun ω ↦ (obs ω, Z ω)) split.injective
      rw [_root_.PMF.map_comp] at h
      exact h.symm
    have hchain : PMF.conditionalEntropy (p.map fun ω ↦ (obs ω, Z ω)) =
        PMF.conditionalEntropy (p.map fun ω ↦ (obs ω, head ω)) +
        PMF.conditionalEntropy (p.map fun ω ↦ ((obs ω, head ω), tail ω)) := by
      simp only [PMF.conditionalEntropy, _root_.PMF.map_comp, Function.comp_def, hent_eq]
      ring
    have hdrop : PMF.conditionalEntropy (p.map fun ω ↦ ((obs ω, head ω), tail ω)) ≤
        PMF.conditionalEntropy (p.map fun ω ↦ (obs ω, tail ω)) := by
      have h := PMF.conditionalEntropy_map_fst_ge
        (p.map fun ω ↦ ((obs ω, head ω), tail ω)) Prod.fst
      simpa only [_root_.PMF.map_comp, Function.comp_def] using h
    have hih := conditionalEntropy_bitString_le_sum p obs n tail
    rw [Fin.sum_univ_succ]
    linarith

/-- Symmetry of binary entropy: `h(1 - x) = h(x)`. -/
private theorem binEntropy_one_sub_eq (x : ℝ) : Real.binEntropy (1 - x) = Real.binEntropy x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel, add_comm]

/-- Binary entropy is nondecreasing on `[0, 1 / 2]`
(via concavity and symmetry `h(1 - x) = h(x)`). -/
private theorem binEntropy_mono_Icc_half {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    Real.binEntropy x ≤ Real.binEntropy y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hden_pos : 0 < 1 - 2 * x := by linarith
    set t : ℝ := (1 - x - y) / (1 - 2 * x)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden_pos.le
    have h1t : 1 - t = (y - x) / (1 - 2 * x) := by
      simp only [t]
      rw [eq_div_iff hden_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne']
      ring
    have h1t0 : 0 ≤ 1 - t := by rw [h1t]; exact div_nonneg (by linarith) hden_pos.le
    have hconv : t * x + (1 - t) * (1 - x) = y := by
      rw [h1t]
      simp only [t]
      have hmul : ((1 - x - y) / (1 - 2 * x) * x + (y - x) / (1 - 2 * x) * (1 - x)) *
          (1 - 2 * x) = y * (1 - 2 * x) := by
        rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hden_pos.ne',
          mul_right_comm, div_mul_cancel₀ _ hden_pos.ne']
        ring
      exact mul_right_cancel₀ hden_pos.ne' hmul
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, by linarith⟩
    have h1xI : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hconc := Real.strictConcave_binEntropy.concaveOn.2 hxI h1xI ht0 h1t0 (by ring)
    simp only [smul_eq_mul, binEntropy_one_sub_eq, hconv] at hconc
    linarith

/-- Explicit numerical bound `h₂(1 / 3) ≤ 14 / 15` (since `3⁵ = 243 ≤ 256 = 2⁸`). -/
theorem binEntropy_one_third_div_log_two_le :
    Real.binEntropy (1 / 3 : ℝ) / Real.log 2 ≤ 14 / 15 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbin : Real.binEntropy (1 / 3 : ℝ) = Real.log 3 - (2 / 3 : ℝ) * Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have h58 : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
    have hpow : Real.log ((3 : ℝ) ^ 5) ≤ Real.log ((2 : ℝ) ^ 8) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hpow
  rw [hbin, div_le_iff₀ hlog2]
  linarith

/-! ### Lemma `lem:index` (Ablayev's One-Way `INDEX` Lower Bound) -/

/-- **Ablayev's One-Way `INDEX` Lower Bound (general error `δ ≤ 1 / 2`)**:
Any `s`-bit randomized one-way protocol solving `INDEX_n` with worst-case error at most `δ ≤ 1 / 2`
satisfies `(1 - h₂(δ)) * n ≤ s`. -/
theorem index_oneWay_lower_bound {n s : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (μ : OneWayRandomized (BitString n) (Fin n) s Bool)
    (hsol : μ.Solves δ (indexFn n)) :
    (1 - Real.binEntropy δ / Real.log 2) * (n : ℝ) ≤ (s : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨P, hP⟩ := hsol.exists_uniformError_le
    let ν : PMF (BitString n) := PMF.uniformOfFintype (BitString n)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    -- `H(Z) = n` and `H(alice(Z)) ≤ s`, hence `n - s ≤ H(Z | alice(Z))`.
    have hHZ : PMF.entropy ν = (n : ℝ) := by
      simp only [ν, PMF.entropy_uniform, BitString, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]
    have hHM : PMF.entropy (ν.map P.alice) ≤ (s : ℝ) := by
      have hle := PMF.entropy_le_log_card (ν.map P.alice)
      simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] using hle
    have hcond_ge : (n : ℝ) - (s : ℝ) ≤
        PMF.conditionalEntropy (ν.map fun z ↦ (P.alice z, z)) := by
      rw [PMF.conditionalEntropy]
      have hinj : Function.Injective (fun z : BitString n ↦ (P.alice z, z)) := fun _ _ h ↦
        (Prod.mk.inj h).2
      have hfst : (ν.map fun z ↦ (P.alice z, z)).map Prod.fst = ν.map P.alice := by
        rw [_root_.PMF.map_comp]; rfl
      rw [PMF.entropy_map_of_injective ν hinj, hfst, hHZ]
      linarith
    -- Coordinate error probabilities `p i = Pr_Z[bob (alice Z) i ≠ Z_i]`.
    let p : Fin n → ℝ := fun i ↦
      (ν.toOuterMeasure {z : BitString n | P.bob (P.alice z) i ≠ z i}).toReal
    have hp_Icc : ∀ i : Fin n, p i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨ENNReal.toReal_nonneg,
       ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.toOuterMeasure_le_one ν _)⟩
    -- Fano's inequality per coordinate (`|Bool| - 1 = 1`, so the `log₂ (|α| - 1)` term vanishes).
    have hfano : ∀ i : Fin n,
        PMF.conditionalEntropy (ν.map fun z ↦ (P.alice z, z i)) ≤
          Real.binEntropy (p i) / Real.log 2 := by
      intro i
      have h := PMF.conditionalEntropy_map_le_binEntropy_add_mul_logb ν
        (fun z : BitString n ↦ z i) P.alice (fun m ↦ P.bob m i)
      simp only [Fintype.card_bool, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.logb_one, mul_zero, add_zero] at h
      exact h
    -- Average of `p i` equals `P.uniformError (indexFn n) ≤ δ`.
    have hp_avg : (∑ i : Fin n, (n : ℝ)⁻¹ * p i) = P.uniformError (indexFn n) := by
      classical
      have hp_eq : ∀ i : Fin n,
          p i = ((Finset.univ.filter fun z : BitString n ↦ P.run z i ≠ indexFn n z i).card : ℝ) /
            (Fintype.card (BitString n) : ℝ) := by
        intro i
        simp only [p, ν, PMF.toOuterMeasure_uniformOfFintype_toReal, OneWayProtocol.run, indexFn]
        rfl
      have hcard_prod : (Finset.univ.filter fun xy : BitString n × Fin n ↦
          P.run xy.1 xy.2 ≠ indexFn n xy.1 xy.2).card =
          ∑ i : Fin n,
            (Finset.univ.filter fun z : BitString n ↦ P.run z i ≠ indexFn n z i).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun xy _ ↦ ⟨xy.2, xy.1⟩) ?_ ?_ ?_
        · intro xy hxy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
          simp [hxy]
        · intro xy₁ _ xy₂ _ h
          cases xy₁; cases xy₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.2 h.1
        · intro ⟨i, z⟩ h
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
          exact ⟨(z, i), by simp [h], rfl⟩
      have hsum_eq : (∑ i : Fin n, (n : ℝ)⁻¹ * p i) =
          (n : ℝ)⁻¹ * ((∑ i : Fin n,
            ((Finset.univ.filter fun z : BitString n ↦ P.run z i ≠ indexFn n z i).card : ℝ)) /
            (Fintype.card (BitString n) : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ hp_eq i
      rw [hsum_eq, OneWayProtocol.uniformError, hcard_prod, Fintype.card_prod, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_sum, inv_mul_eq_div, div_div]
    -- Jensen's inequality for concave `binEntropy` + monotonicity on `[0, 1 / 2]`.
    have hjensen : (∑ i : Fin n, Real.binEntropy (p i)) ≤ (n : ℝ) * Real.binEntropy δ := by
      have hw1 : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hnR.ne']
      have hJ := Real.strictConcave_binEntropy.concaveOn.le_map_sum
        (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := p)
        (fun _ _ ↦ by positivity) hw1 (fun i _ ↦ hp_Icc i)
      simp only [smul_eq_mul, ← Finset.mul_sum, hp_avg] at hJ
      have herr_nn : 0 ≤ P.uniformError (indexFn n) := by
        simp only [OneWayProtocol.uniformError]
        positivity
      have hmono : Real.binEntropy (P.uniformError (indexFn n)) ≤ Real.binEntropy δ :=
        binEntropy_mono_Icc_half herr_nn hP hδ
      have hmul := mul_le_mul_of_nonneg_left (hJ.trans hmono) hnR.le
      rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul] at hmul
      exact hmul
    -- Combine chain rule, Fano, and Jensen.
    have hsub := conditionalEntropy_bitString_le_sum ν P.alice n id
    have hsum_fano : (∑ i : Fin n, PMF.conditionalEntropy (ν.map fun z ↦ (P.alice z, z i))) ≤
        (∑ i : Fin n, Real.binEntropy (p i)) / Real.log 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i _ ↦ hfano i
    have hupper : PMF.conditionalEntropy (ν.map fun z ↦ (P.alice z, z)) ≤
        (n : ℝ) * (Real.binEntropy δ / Real.log 2) := by
      have h1 : (∑ i : Fin n, Real.binEntropy (p i)) / Real.log 2 ≤
          ((n : ℝ) * Real.binEntropy δ) / Real.log 2 :=
        div_le_div_of_nonneg_right hjensen hlog2.le
      have h2 : ((n : ℝ) * Real.binEntropy δ) / Real.log 2 =
          (n : ℝ) * (Real.binEntropy δ / Real.log 2) := mul_div_assoc _ _ _
      exact (hsub.trans hsum_fano).trans (h1.trans_eq h2)
    linarith

/-- **Lemma `lem:index` (`arXiv:2604.20394`, Section 3; Ablayev 1996)**:
Any `s`-bit one-way randomized protocol solving `INDEX_n` with error probability at most `1 / 3`
(success probability at least `2 / 3`) satisfies `n ≤ 15 * s`, i.e., `s = Ω(n)`. -/
theorem index_oneWay_lower_bound_two_thirds {n s : ℕ}
    (μ : OneWayRandomized (BitString n) (Fin n) s Bool)
    (hsol : μ.Solves (1 / 3) (indexFn n)) :
    n ≤ 15 * s := by
  have hgen := index_oneWay_lower_bound (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) μ hsol
  have h14 := binEntropy_one_third_div_log_two_le
  have h15 : (1 / 15 : ℝ) * (n : ℝ) ≤ (s : ℝ) := by
    have hle : (1 / 15 : ℝ) ≤ 1 - Real.binEntropy (1 / 3 : ℝ) / Real.log 2 := by linarith
    exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hgen
  have hR : (n : ℝ) ≤ (15 * s : ℕ) := by push_cast; linarith
  exact_mod_cast hR

/-! ### Streaming-to-Index Reduction (with Bob-Dependent Decoder) -/

/-- One-pass randomized streaming space lower bound from an `INDEX_n` stream reduction:
if `μ` uses at most `s` bits on streams of length `≤ m` and solves `R` with error at most `1 / 3`,
and `u : BitString n → List α`, `v : Fin n → List α`, `dec : Fin n → β → Bool` satisfy
`(u z ++ v i).length ≤ m` and `R (u z ++ v i) b → dec i b = z i`, then `n ≤ 15 * s`. -/
theorem streaming_space_lower_bound_of_index_reduction {σ α β : Type*} {n m s : ℕ}
    {R : List α → β → Prop} {μ : Randomized σ α β}
    (hsp : μ.SpaceLE m s) (hsol : μ.Solves (1 / 3) R m)
    (u : BitString n → List α) (v : Fin n → List α) (dec : Fin n → β → Bool)
    (hlen : ∀ z i, (u z ++ v i).length ≤ m)
    (hdec : ∀ z i b, R (u z ++ v i) b → dec i b = z i) :
    n ≤ 15 * s := by
  classical
  let toOneWay : Algorithm σ α β → OneWayProtocol (BitString n) (Fin n) s Bool := fun A ↦
    if h : A.SpaceLE m s then
      let _ : Nonempty σ := ⟨A.init⟩
      { alice := fun z ↦ h.choose (A.state (u z))
        bob := fun msg i ↦
          dec i (A.output (A.stateFrom (Function.invFunOn h.choose (A.reachable m) msg) (v i))) }
    else
      { alice := fun _ _ ↦ false
        bob := fun _ _ ↦ false }
  refine index_oneWay_lower_bound_two_thirds (μ.map toOneWay) fun z i ↦ ?_
  have hrun : ∀ A ∈ μ.support, (toOneWay A).run z i = dec i (A.run (u z ++ v i)) := by
    intro A hA
    have hAsp : A.SpaceLE m s := hsp A hA
    have hu_len : (u z).length ≤ m := by
      have := hlen z i
      simp only [List.length_append] at this
      omega
    have : Nonempty σ := ⟨A.init⟩
    have hinv : Function.invFunOn hAsp.choose (A.reachable m) (hAsp.choose (A.state (u z))) =
        A.state (u z) :=
      hAsp.choose_spec.leftInvOn_invFunOn (A.state_mem_reachable hu_len)
    simp only [toOneWay, dite_eq_left hAsp, OneWayProtocol.run, hinv, Algorithm.run,
      Algorithm.state_append]
  have herr_le : OneWayRandomized.errorProb (μ.map toOneWay) (indexFn n) z i ≤
      μ.errorProb R (u z ++ v i) := by
    rw [OneWayRandomized.errorProb, _root_.PMF.toOuterMeasure_map_apply, Randomized.errorProb]
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top μ _) ?_
    rw [_root_.PMF.toOuterMeasure_apply, _root_.PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun A ↦ ?_
    by_cases hA : A ∈ μ.support
    · by_cases hpre : (toOneWay A).run z i ≠ indexFn n z i
      · have hbad : ¬R (u z ++ v i) (A.run (u z ++ v i)) := fun hR ↦
          hpre ((hrun A hA).trans (hdec z i _ hR))
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq]
        rw [ite_eq_left hpre, ite_eq_left hbad]
      · simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq]
        rw [ite_eq_right hpre]
        exact bot_le
    · have h0 : μ A = 0 := (_root_.PMF.apply_eq_zero_iff μ A).mpr hA
      simp [Set.indicator_apply, h0]
  exact herr_le.trans (hsol (u z ++ v i) (hlen z i))

end Papers.arxiv_2604_20394
