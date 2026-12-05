module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amatya Sharma, Santhoshini Velusamy,
   "Characterizing Streaming Decidability of CSPs via Non-Redundancy", arXiv:2604.21922,
   https://arxiv.org/abs/2604.21922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Communication Protocols and the INDEX Lower Bound

This module defines deterministic and public-coin one-way two-party communication protocols,
establishes the information-theoretic `Ω(m)` lower bound for the `INDEX_m` problem (Lemma
`lem:index-lb` of `arXiv:2604.21922`, `main.tex:604-607`), and provides the reduction turning a
single-pass randomized streaming algorithm into a public-coin one-way protocol.

## Main definitions

* `Papers.arxiv_2604_21922.OneWayProtocol`: deterministic one-way communication protocol.
* `Papers.arxiv_2604_21922.PublicCoinOneWay`: public-coin one-way communication protocol.
* `Papers.arxiv_2604_21922.indexFun`: the `INDEX_m` Boolean function.
* `Papers.arxiv_2604_21922.streamingToOneWay`: simulation of a streaming algorithm by a
  one-way protocol.

## Main results

* `Papers.arxiv_2604_21922.publicCoinOneWay_index_lower_bound`: every public-coin one-way
  protocol solving `INDEX_m` with worst-case error `ε ≤ 1 / 2` and message length at most `b`
  satisfies `(1 - Real.binEntropy ε / Real.log 2) * m ≤ b`.
* `Papers.arxiv_2604_21922.publicCoinOneWay_index_lower_bound_one_third`: for error `≤ 1 / 3`,
  `m ≤ 15 * b`.
* `Papers.arxiv_2604_21922.randomizedStreaming_index_lower_bound`: streaming-to-`INDEX_m`
  space lower bound.
-/

public section

namespace Papers.arxiv_2604_21922

open Cslib Cslib.Probability Cslib.Streaming Finset

/-- A deterministic one-way communication protocol between Alice (holding `x : X`) and Bob
(holding `y : Y`) with outputs in `Z`: Alice sends a `msgLen`-bit string to Bob, who computes
the output from the message and his input. -/
@[ext]
structure OneWayProtocol (X Y Z : Type*) where
  /-- The length in bits of Alice's message. -/
  msgLen : ℕ
  /-- Alice's message function. -/
  alice : X → BitString msgLen
  /-- Bob's output function. -/
  bob : BitString msgLen → Y → Z

namespace OneWayProtocol

variable {X Y Z : Type*}

/-- Output of a deterministic one-way protocol on inputs `x` and `y`. -/
@[expose] def run (p : OneWayProtocol X Y Z) (x : X) (y : Y) : Z :=
  p.bob (p.alice x) y

/-- Deterministic one-way protocols as a `Cslib.RandomizedCost` model with message-length cost. -/
@[expose] def randomizedCost (X Y Z : Type*) :
    RandomizedCost (OneWayProtocol X Y Z) (X × Y) Z where
  eval p q := p.run q.1 q.2
  cost p := p.msgLen

end OneWayProtocol

/-- A public-coin one-way communication protocol: a distribution over deterministic one-way
protocols. -/
abbrev PublicCoinOneWay (X Y Z : Type*) : Type _ :=
  PMF (OneWayProtocol X Y Z)

namespace PublicCoinOneWay

variable {X Y Z : Type*}

/-- The probability that a protocol drawn from `μ` fails to output `f x y` on `(x, y)`. -/
@[expose] noncomputable def errorProbFun (μ : PublicCoinOneWay X Y Z) (f : X → Y → Z)
    (x : X) (y : Y) : ℝ :=
  (OneWayProtocol.randomizedCost X Y Z).errorProb μ (fun q z => f q.1 q.2 = z) (x, y)

/-- `μ` computes `f` with worst-case error at most `ε`. -/
@[expose] def SolvesFun (μ : PublicCoinOneWay X Y Z) (ε : ℝ) (f : X → Y → Z) : Prop :=
  ∀ x y, μ.errorProbFun f x y ≤ ε

/-- Every protocol in the support of `μ` sends at most `b` bits. -/
@[expose] def MsgLenLE (μ : PublicCoinOneWay X Y Z) (b : ℕ) : Prop :=
  ∀ p ∈ μ.support, p.msgLen ≤ b

/-- Averaging argument (Yao's principle, easy direction): if a public-coin one-way protocol `μ`
solves `f` with worst-case error `≤ ε`, then for every input distribution `ν` some deterministic
protocol in `μ.support` has distributional error `≤ ε` under `ν`. -/
theorem exists_det_distributionalError_le {μ : PublicCoinOneWay X Y Z} {ε : ℝ} {f : X → Y → Z}
    (hμ : μ.SolvesFun ε f) (ν : PMF (X × Y)) :
    ∃ p ∈ μ.support,
      (OneWayProtocol.randomizedCost X Y Z).distributionalError p ν
        (fun q z => f q.1 q.2 = z) ≤ ε := by
  have hsol : (OneWayProtocol.randomizedCost X Y Z).Solves μ ε
      (fun q z => f q.1 q.2 = z) Set.univ := fun ⟨x, y⟩ _ => hμ x y
  exact hsol.exists_distributionalError_le ν (fun _ _ => trivial)

end PublicCoinOneWay

/-- The `INDEX_m` communication problem: Alice holds `x : BitString m`, Bob holds `i : Fin m`,
and Bob must output `x i`. -/
@[expose] def indexFun (m : ℕ) (x : BitString m) (i : Fin m) : Bool :=
  x i

/-! ### Information-theoretic lemmas for the `INDEX_m` lower bound -/

private theorem conditionalEntropy_bitString_le_sum {Ω M : Type*} [Finite M] (ν : PMF Ω)
    (obs : Ω → M) : ∀ {m : ℕ} (X : Ω → BitString m),
    PMF.conditionalEntropy (ν.map fun ω => (obs ω, X ω)) ≤
      ∑ i : Fin m, PMF.conditionalEntropy (ν.map fun ω => (obs ω, X ω i))
  | 0, X => by
    have hconst : (ν.map fun ω => (obs ω, X ω)) =
        (ν.map obs).map (fun m => (m, Fin.elim0)) := by
      rw [PMF.map_comp]
      refine congrArg (ν.map ·) (funext fun ω => ?_)
      exact Prod.ext rfl (Subsingleton.elim _ _)
    rw [Fin.sum_univ_zero, PMF.conditionalEntropy, hconst,
      PMF.entropy_map_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hfst : ((ν.map obs).map fun m => (m, (Fin.elim0 : BitString 0))).map Prod.fst =
        ν.map obs := by
      rw [PMF.map_comp]
      exact PMF.map_id _
    rw [hfst, sub_self]
  | m + 1, X => by
    let head : Ω → Bool := fun ω => X ω 0
    let tail : Ω → BitString m := fun ω => Fin.tail (X ω)
    have hsplit : PMF.conditionalEntropy (ν.map fun ω => (obs ω, X ω)) =
        PMF.conditionalEntropy (ν.map fun ω => (obs ω, (head ω, tail ω))) := by
      let e : BitString (m + 1) ≃ Bool × BitString m :=
        { toFun := fun x => (x 0, Fin.tail x)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => Fin.cons_self_tail x
          right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp) }
      simp only [PMF.conditionalEntropy]
      have h1 : (ν.map fun ω => (obs ω, (head ω, tail ω))) =
          (ν.map fun ω => (obs ω, X ω)).map (Prod.map id e) := by
        rw [PMF.map_comp]; rfl
      have h2 : (ν.map fun ω => (obs ω, (head ω, tail ω))).map Prod.fst =
          (ν.map fun ω => (obs ω, X ω)).map Prod.fst := by
        simp only [PMF.map_comp]; rfl
      rw [h1, PMF.entropy_map_of_injective _ (Function.injective_id.prodMap e.injective), ← h1, h2]
    have hstep1 : PMF.conditionalEntropy (ν.map fun ω => (obs ω, (head ω, tail ω))) ≤
        PMF.conditionalEntropy (ν.map fun ω => (obs ω, head ω)) +
          PMF.conditionalEntropy (ν.map fun ω => ((obs ω, head ω), tail ω)) := by
      have hsub := PMF.conditionalEntropy_le_add_conditionalEntropy ν obs head
        (fun ω => (head ω, tail ω))
      have heq : PMF.conditionalEntropy (ν.map fun ω => ((obs ω, head ω), (head ω, tail ω))) =
          PMF.conditionalEntropy (ν.map fun ω => ((obs ω, head ω), tail ω)) := by
        simp only [PMF.conditionalEntropy]
        have hm : (ν.map fun ω => ((obs ω, head ω), (head ω, tail ω))) =
            (ν.map fun ω => ((obs ω, head ω), tail ω)).map (fun p => (p.1, (p.1.2, p.2))) := by
          rw [PMF.map_comp]; rfl
        have hfst : (ν.map fun ω => ((obs ω, head ω), (head ω, tail ω))).map Prod.fst =
            (ν.map fun ω => ((obs ω, head ω), tail ω)).map Prod.fst := by
          simp only [PMF.map_comp]; rfl
        rw [hm, PMF.entropy_map_of_injective _ (fun a b hab => by
          have h1 := (Prod.mk.inj hab).1
          have h2 := (Prod.mk.inj (Prod.mk.inj hab).2).2
          exact Prod.ext h1 h2), ← hm, hfst]
      linarith
    have hdrop : PMF.conditionalEntropy (ν.map fun ω => ((obs ω, head ω), tail ω)) ≤
        PMF.conditionalEntropy (ν.map fun ω => (obs ω, tail ω)) := by
      have h := PMF.conditionalEntropy_map_fst_ge
        (ν.map fun ω => ((obs ω, head ω), tail ω)) Prod.fst
      simpa only [PMF.map_comp, Function.comp_def] using h
    have ih := conditionalEntropy_bitString_le_sum ν obs tail
    rw [Fin.sum_univ_succ]
    have htail_sum : ∑ i : Fin m, PMF.conditionalEntropy (ν.map fun ω => (obs ω, tail ω i)) =
        ∑ i : Fin m, PMF.conditionalEntropy (ν.map fun ω => (obs ω, X ω i.succ)) := rfl
    linarith

/-- Binary Fano inequality for a single Boolean prediction: `H(X | M) ≤ h₂(Pr[X ≠ g(M)]) / log 2`.
-/
private theorem conditionalEntropy_bool_le_binEntropy {Ω M : Type*} [Finite M] (ν : PMF Ω)
    (obs : Ω → M) (X : Ω → Bool) (g : M → Bool) :
    PMF.conditionalEntropy (ν.map fun ω => (obs ω, X ω)) ≤
      Real.binEntropy ((ν.map fun ω => xor (X ω) (g (obs ω))) true).toReal / Real.log 2 := by
  let pred : Ω → Bool := fun ω => g (obs ω)
  let err : Ω → Bool := fun ω => xor (X ω) (pred ω)
  have hdp : PMF.conditionalEntropy (ν.map fun ω => (obs ω, X ω)) ≤
      PMF.conditionalEntropy (ν.map fun ω => (pred ω, X ω)) := by
    have h := PMF.conditionalEntropy_map_fst_ge (ν.map fun ω => (obs ω, X ω)) g
    simpa only [PMF.map_comp, Function.comp_def] using h
  have hxor : PMF.conditionalEntropy (ν.map fun ω => (pred ω, X ω)) =
      PMF.conditionalEntropy (ν.map fun ω => (pred ω, err ω)) := by
    simp only [PMF.conditionalEntropy]
    have hmap : (ν.map fun ω => (pred ω, err ω)) =
        (ν.map fun ω => (pred ω, X ω)).map (fun p => (p.1, xor p.2 p.1)) := by
      rw [PMF.map_comp]; rfl
    have hinj : Function.Injective (fun p : Bool × Bool => (p.1, xor p.2 p.1)) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have ha : a₁ = a₂ := (Prod.mk.inj h).1
      have hb : xor b₁ a₁ = xor b₂ a₂ := (Prod.mk.inj h).2
      subst ha
      cases a₁ <;> cases b₁ <;> cases b₂ <;> simp_all
    have hfst : (ν.map fun ω => (pred ω, err ω)).map Prod.fst =
        (ν.map fun ω => (pred ω, X ω)).map Prod.fst := by
      simp only [PMF.map_comp]; rfl
    rw [hmap, PMF.entropy_map_of_injective _ hinj, ← hmap, hfst]
  have hcond_le : PMF.conditionalEntropy (ν.map fun ω => (pred ω, err ω)) ≤
      PMF.entropy (ν.map err) := by
    have h := PMF.conditionalEntropy_map_fst_ge
      (ν.map fun ω => (pred ω, err ω)) (fun _ => ())
    have hconst : (ν.map fun ω => (pred ω, err ω)).map (fun pair => ((), pair.2)) =
        (ν.map err).map ((), ·) := by
      simp only [PMF.map_comp]; rfl
    rw [hconst, PMF.conditionalEntropy_map_const] at h
    exact h
  have hent : PMF.entropy (ν.map err) =
      Real.binEntropy ((ν.map err) true).toReal / Real.log 2 := by
    rw [PMF.entropy_eq_sum, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hsum : ((ν.map err) true).toReal + ((ν.map err) false).toReal = 1 := by
      have h := PMF.sum_toReal (ν.map err)
      rwa [Fintype.sum_bool] at h
    have hfalse : ((ν.map err) false).toReal = 1 - ((ν.map err) true).toReal := by linarith
    rw [hfalse]
  linarith

/-- For a deterministic one-way protocol `p` with distributional error `≤ ε ≤ 1 / 2` on uniform
`(x, i) : BitString m × Fin m`, the message length satisfies
`(1 - Real.binEntropy ε / Real.log 2) * m ≤ p.msgLen`. -/
theorem det_index_lower_bound {m : ℕ} [Nonempty (Fin m)] {ε : ℝ} (hε : ε ≤ 1 / 2)
    (p : OneWayProtocol (BitString m) (Fin m) Bool)
    (herr : (OneWayProtocol.randomizedCost (BitString m) (Fin m) Bool).distributionalError p
      (PMF.uniformOfFintype (BitString m × Fin m)) (fun q z => indexFun m q.1 q.2 = z) ≤ ε) :
    (1 - Real.binEntropy ε / Real.log 2) * (m : ℝ) ≤ (p.msgLen : ℝ) := by
  classical
  have hm : 0 < m := Fin.pos (Classical.arbitrary (Fin m))
  let ν : PMF (BitString m) := PMF.uniformOfFintype (BitString m)
  -- Step 1: Relate H(X), H(M), and H(X | M).
  have hHX : PMF.entropy ν = (m : ℝ) := by
    rw [PMF.entropy_uniform, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hHM : PMF.entropy (ν.map p.alice) ≤ (p.msgLen : ℝ) := by
    calc PMF.entropy (ν.map p.alice)
        ≤ Real.logb 2 (Fintype.card (BitString p.msgLen)) := PMF.entropy_le_log_card _
      _ = (p.msgLen : ℝ) := by
          rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hchain : PMF.entropy (ν.map p.alice) +
      PMF.conditionalEntropy (ν.map fun x => (p.alice x, x)) = PMF.entropy ν := by
    rw [PMF.conditionalEntropy,
      PMF.entropy_map_of_injective ν (fun _ _ h => (Prod.mk.inj h).2)]
    have hfst : (ν.map fun x => (p.alice x, x)).map Prod.fst = ν.map p.alice := by
      rw [PMF.map_comp]; rfl
    rw [hfst]; ring
  -- Step 2: Subadditivity + binary Fano per coordinate.
  let e_i : Fin m → ℝ := fun i =>
    ((ν.map fun x => xor (x i) (p.bob (p.alice x) i)) true).toReal
  have hcond_le : PMF.conditionalEntropy (ν.map fun x => (p.alice x, x)) ≤
      (∑ i : Fin m, Real.binEntropy (e_i i)) / Real.log 2 := by
    calc PMF.conditionalEntropy (ν.map fun x => (p.alice x, x))
        ≤ ∑ i : Fin m, PMF.conditionalEntropy (ν.map fun x => (p.alice x, x i)) :=
          conditionalEntropy_bitString_le_sum ν p.alice id
      _ ≤ ∑ i : Fin m, Real.binEntropy (e_i i) / Real.log 2 :=
          Finset.sum_le_sum fun i _ =>
            conditionalEntropy_bool_le_binEntropy ν p.alice (fun x => x i) (fun w => p.bob w i)
      _ = (∑ i : Fin m, Real.binEntropy (e_i i)) / Real.log 2 := (Finset.sum_div _ _ _).symm
  -- Step 3: Average per-coordinate error equals distributional error under uniform (x, i).
  have havg_eq : (∑ i : Fin m, e_i i) / (m : ℝ) =
      (OneWayProtocol.randomizedCost (BitString m) (Fin m) Bool).distributionalError p
        (PMF.uniformOfFintype (BitString m × Fin m)) (fun q z => indexFun m q.1 q.2 = z) := by
    have hcard_prod : (Fintype.card (BitString m × Fin m) : ℝ) = (2 ^ m : ℝ) * (m : ℝ) := by
      simp [Fintype.card_prod]
    have he_i (i : Fin m) : e_i i =
        (#{x : BitString m | indexFun m x i ≠ p.run x i} : ℝ) / (2 ^ m : ℝ) := by
      have hset : {x : BitString m | xor (x i) (p.bob (p.alice x) i) = true} =
          {x : BitString m | indexFun m x i ≠ p.run x i} := by
        ext x
        cases hx : x i <;> cases hb : p.bob (p.alice x) i <;>
          simp [indexFun, OneWayProtocol.run, hx, hb]
      have h1 : e_i i =
          (ν.toOuterMeasure {x : BitString m | indexFun m x i ≠ p.run x i}).toReal := by
        dsimp only [e_i]
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        congr 2
      rw [h1]
      have h2 := PMF.toOuterMeasure_uniformOfFintype_toReal
        {x : BitString m | indexFun m x i ≠ p.run x i}
      rw [h2]
      simp
    have herr_eq : (OneWayProtocol.randomizedCost (BitString m) (Fin m) Bool).distributionalError p
        (PMF.uniformOfFintype (BitString m × Fin m)) (fun q z => indexFun m q.1 q.2 = z) =
        (#{q : BitString m × Fin m | indexFun m q.1 q.2 ≠ p.run q.1 q.2} : ℝ) /
          ((2 ^ m : ℝ) * (m : ℝ)) := by
      unfold RandomizedCost.distributionalError PMF.errorProb
      simp only [OneWayProtocol.randomizedCost]
      have h2 := PMF.toOuterMeasure_uniformOfFintype_toReal
        {q : BitString m × Fin m | ¬indexFun m q.1 q.2 = p.run q.1 q.2}
      rw [h2, hcard_prod]
      rfl
    have hcount : (#{q : BitString m × Fin m | indexFun m q.1 q.2 ≠ p.run q.1 q.2} : ℕ) =
        ∑ i : Fin m, #{x : BitString m | indexFun m x i ≠ p.run x i} := by
      simp only [Finset.card_filter]
      rw [Fintype.sum_prod_type_right]
    rw [herr_eq, hcount, Nat.cast_sum]
    simp_rw [he_i]
    rw [← Finset.sum_div, div_div, mul_comm (2 ^ m : ℝ) (m : ℝ)]
  -- Step 4: Jensen's inequality on `Real.binEntropy` and monotonicity on `[0, 1/2]`.
  let ebar : ℝ := (∑ i : Fin m, e_i i) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have he_mem : ∀ i ∈ (Finset.univ : Finset (Fin m)), e_i i ∈ Set.Icc (0 : ℝ) 1 := fun i _ =>
    ⟨ENNReal.toReal_nonneg, PMF.toReal_apply_le_one _ _⟩
  have hjen := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin m => (m : ℝ)⁻¹) (p := e_i)
    (fun _ _ => by positivity)
    (by simp [hm_pos.ne'])
    he_mem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
  have havg_eq' : (m : ℝ)⁻¹ * ∑ i : Fin m, e_i i = ebar := by
    simp [ebar, div_eq_inv_mul]
  rw [havg_eq'] at hjen
  have hebar_nonneg : 0 ≤ ebar :=
    div_nonneg (Finset.sum_nonneg fun i _ => (he_mem i (Finset.mem_univ i)).1) hm_pos.le
  have hebar_le : ebar ≤ ε := by
    change (∑ i : Fin m, e_i i) / (m : ℝ) ≤ ε
    rw [havg_eq]
    exact herr
  have hbin_mono : Real.binEntropy ebar ≤ Real.binEntropy ε :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hebar_nonneg, hebar_le.trans (by linarith)⟩
      ⟨hebar_nonneg.trans hebar_le, by linarith⟩
      hebar_le
  have hsum_bin : ∑ i : Fin m, Real.binEntropy (e_i i) ≤ (m : ℝ) * Real.binEntropy ε := by
    have h1 : (m : ℝ)⁻¹ * ∑ i : Fin m, Real.binEntropy (e_i i) ≤ Real.binEntropy ε :=
      hjen.trans hbin_mono
    have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at h2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfinal_cond : PMF.conditionalEntropy (ν.map fun x => (p.alice x, x)) ≤
      (Real.binEntropy ε / Real.log 2) * (m : ℝ) := by
    calc PMF.conditionalEntropy (ν.map fun x => (p.alice x, x))
        ≤ (∑ i : Fin m, Real.binEntropy (e_i i)) / Real.log 2 := hcond_le
      _ ≤ ((m : ℝ) * Real.binEntropy ε) / Real.log 2 :=
          div_le_div_of_nonneg_right hsum_bin hlog2_pos.le
      _ = (Real.binEntropy ε / Real.log 2) * (m : ℝ) := by ring
  linarith

/-- **Lemma `lem:index-lb` (`main.tex:604-607`)**, general error `ε ≤ 1 / 2`: every public-coin
one-way communication protocol for `INDEX_m` with worst-case error at most `ε ≤ 1 / 2` and
message length at most `b` satisfies `(1 - Real.binEntropy ε / Real.log 2) * m ≤ b`. -/
theorem publicCoinOneWay_index_lower_bound {m b : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (μ : PublicCoinOneWay (BitString m) (Fin m) Bool)
    (hsol : μ.SolvesFun ε (indexFun m)) (hlen : μ.MsgLenLE b) :
    (1 - Real.binEntropy ε / Real.log 2) * (m : ℝ) ≤ (b : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨p, hp_supp, hp_err⟩ := PublicCoinOneWay.exists_det_distributionalError_le hsol
    (PMF.uniformOfFintype (BitString m × Fin m))
  have hdet := det_index_lower_bound hε p hp_err
  have hpb : (p.msgLen : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlen p hp_supp
  linarith

/-- Numerical constant for error `1 / 3`: `1 / 15 < 1 - Real.binEntropy (1 / 3) / Real.log 2`
(from `3 ^ 5 = 243 < 256 = 2 ^ 8`). -/
theorem one_fifteenth_lt_one_sub_binEntropy_one_third :
    (1 / 15 : ℝ) < 1 - Real.binEntropy (1 / 3) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h28 : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 := by norm_num
  have hlog3 : 5 * Real.log 3 < 8 * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) h28
    simpa [Real.log_pow] using h
  have hbin : Real.binEntropy (1 / 3) = Real.log 3 - (2 / 3) * Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    have h1 : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring
  rw [hbin]
  have hdiv : (Real.log 3 - (2 / 3) * Real.log 2) / Real.log 2 < 14 / 15 := by
    rw [div_lt_iff₀ hlog2_pos]
    linarith
  linarith

/-- Numerical constant for error `1 / 3`: `1 / 15 ≤ 1 - Real.binEntropy (1 / 3) / Real.log 2`. -/
theorem one_fifteenth_le_one_sub_binEntropy_one_third :
    (1 / 15 : ℝ) ≤ 1 - Real.binEntropy (1 / 3) / Real.log 2 :=
  one_fifteenth_lt_one_sub_binEntropy_one_third.le

/-- **Lemma `lem:index-lb` (`main.tex:604-607`)**, error `1 / 3`: every public-coin one-way
communication protocol for `INDEX_m` with error probability at most `1 / 3` and message length
at most `b` satisfies `m ≤ 15 * b`. -/
theorem publicCoinOneWay_index_lower_bound_one_third {m b : ℕ}
    (μ : PublicCoinOneWay (BitString m) (Fin m) Bool)
    (hsol : μ.SolvesFun (1 / 3) (indexFun m)) (hlen : μ.MsgLenLE b) :
    m ≤ 15 * b := by
  have h1 := publicCoinOneWay_index_lower_bound (by norm_num) μ hsol hlen
  have h2 := one_fifteenth_le_one_sub_binEntropy_one_third
  have h3 : (m : ℝ) / 15 ≤ (b : ℝ) := by
    calc (m : ℝ) / 15 = (1 / 15 : ℝ) * (m : ℝ) := by ring
      _ ≤ (1 - Real.binEntropy (1 / 3) / Real.log 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg m)
      _ ≤ (b : ℝ) := h1
  have h4 : (m : ℝ) ≤ (15 * b : ℕ) := by push_cast; linarith
  exact_mod_cast h4

/-- Asymptotic form of Lemma `lem:index-lb`: no family of public-coin one-way protocols solves
`INDEX_m` with error at most `1 / 3` using `o(m)` bits of communication. -/
theorem not_isLittleO_publicCoinOneWay_index (b : ℕ → ℕ)
    (hprot : ∀ m, ∃ μ : PublicCoinOneWay (BitString m) (Fin m) Bool,
      μ.SolvesFun (1 / 3) (indexFun m) ∧ μ.MsgLenLE (b m)) :
    ¬ ((fun m : ℕ => (b m : ℝ)) =o[Filter.atTop] (fun m : ℕ => (m : ℝ))) := by
  intro ho
  have hev := (Asymptotics.isLittleO_iff.mp ho) (show (0 : ℝ) < 1 / 15 by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let m := max N 1
  obtain ⟨μ, hsol, hlen⟩ := hprot m
  have hub := hN m (le_max_left N 1)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hub
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hstrict := one_fifteenth_lt_one_sub_binEntropy_one_third
  have hlb_strict := publicCoinOneWay_index_lower_bound (by norm_num) μ hsol hlen
  nlinarith

/-! ### Converting a single-pass streaming algorithm to a one-way protocol -/

/-- Turn a deterministic streaming algorithm with `b`-bit encoding `enc` on states reachable on
streams of length at most `m` into a `b`-bit deterministic one-way communication protocol. -/
noncomputable def streamingToOneWay {σ α β X Y Z : Type*} (A : Algorithm σ α β) (m b : ℕ)
    (enc : σ → BitString b) (u : X → List α) (v : Y → List α) (d : β → Z) :
    OneWayProtocol X Y Z where
  msgLen := b
  alice x := enc (A.state (u x))
  bob msg y :=
    have : Nonempty σ := ⟨A.init⟩
    d (A.output (A.stateFrom (Function.invFunOn enc (A.reachable m) msg) (v y)))

/-- The simulating one-way protocol computes `d (A.run (u x ++ v y))` whenever `enc` is injective
on `A.reachable m` and `(u x).length ≤ m`. -/
theorem run_streamingToOneWay {σ α β X Y Z : Type*} (A : Algorithm σ α β) {m b : ℕ}
    {enc : σ → BitString b} (henc : Set.InjOn enc (A.reachable m))
    (u : X → List α) (v : Y → List α) (d : β → Z) {x : X} (hx : (u x).length ≤ m) (y : Y) :
    (streamingToOneWay A m b enc u v d).run x y = d (A.run (u x ++ v y)) := by
  have : Nonempty σ := ⟨A.init⟩
  have hdec : Function.invFunOn enc (A.reachable m) (enc (A.state (u x))) = A.state (u x) :=
    henc.leftInvOn_invFunOn (A.state_mem_reachable hx)
  simp only [streamingToOneWay, OneWayProtocol.run, hdec, Algorithm.run, Algorithm.state_append]

/-- Any randomized single-pass streaming algorithm with `b` bits of space on Alice's streams
yields a `b`-bit public-coin one-way protocol with the same error probability. -/
theorem exists_publicCoinOneWay_of_randomizedStreaming {σ α β X Y Z : Type*}
    (μ : Randomized σ α β) {m b : ℕ} (hμ : μ.SpaceLE m b)
    (u : X → List α) (v : Y → List α) (hu : ∀ x, (u x).length ≤ m) (d : β → Z)
    (f : X → Y → Z) {ε : ℝ}
    (hf : ∀ x y, (μ.toOuterMeasure {A | d (A.run (u x ++ v y)) ≠ f x y}).toReal ≤ ε) :
    ∃ π : PublicCoinOneWay X Y Z, π.SolvesFun ε f ∧ π.MsgLenLE b := by
  classical
  let P : Algorithm σ α β → OneWayProtocol X Y Z := fun A =>
    if h : A.SpaceLE m b then streamingToOneWay A m b h.choose u v d
    else ⟨b, fun _ => fun _ => false, fun _ _ => d (A.output A.init)⟩
  refine ⟨μ.map P, ?_, ?_⟩
  · intro x y
    refine le_trans ?_ (hf x y)
    unfold PublicCoinOneWay.errorProbFun RandomizedCost.errorProb PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ ?_)
    rintro A ⟨hA, hsupp⟩
    have hs := hμ A hsupp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, OneWayProtocol.randomizedCost, P,
      dite_eq_left hs] at hA ⊢
    rwa [run_streamingToOneWay A hs.choose_spec u v d (hu x) y, eq_comm] at hA
  · intro p hp
    obtain ⟨A, hA, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
    simp only [P, dite_eq_left (hμ A hA), streamingToOneWay, le_refl]

/-- Direct streaming-to-`INDEX_t` lower bound: if a randomized streaming algorithm with `b` bits
of space on streams of length at most `m` solves `INDEX_t` via `(u, v, d)` with error `ε ≤ 1 / 2`,
then `(1 - Real.binEntropy ε / Real.log 2) * t ≤ b`. -/
theorem randomizedStreaming_index_lower_bound {σ α β : Type*} {t m b : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / 2) (μ : Randomized σ α β) (hμ : μ.SpaceLE m b)
    (u : BitString t → List α) (v : Fin t → List α) (hu : ∀ x, (u x).length ≤ m) (d : β → Bool)
    (hf : ∀ x i, (μ.toOuterMeasure {A | d (A.run (u x ++ v i)) ≠ x i}).toReal ≤ ε) :
    (1 - Real.binEntropy ε / Real.log 2) * (t : ℝ) ≤ (b : ℝ) := by
  obtain ⟨π, hsol, hlen⟩ :=
    exists_publicCoinOneWay_of_randomizedStreaming μ hμ u v hu d (indexFun t) hf
  exact publicCoinOneWay_index_lower_bound hε π hsol hlen

/-- Direct streaming-to-`INDEX_t` lower bound for error `1 / 3`: `t ≤ 15 * b`. -/
theorem randomizedStreaming_index_lower_bound_one_third {σ α β : Type*} {t m b : ℕ}
    (μ : Randomized σ α β) (hμ : μ.SpaceLE m b)
    (u : BitString t → List α) (v : Fin t → List α) (hu : ∀ x, (u x).length ≤ m) (d : β → Bool)
    (hf : ∀ x i, (μ.toOuterMeasure {A | d (A.run (u x ++ v i)) ≠ x i}).toReal ≤ 1 / 3) :
    t ≤ 15 * b := by
  obtain ⟨π, hsol, hlen⟩ :=
    exists_publicCoinOneWay_of_randomizedStreaming μ hμ u v hu d (indexFun t) hf
  exact publicCoinOneWay_index_lower_bound_one_third π hsol hlen

/-- Non-vacuity witness for `OneWayProtocol`: the trivial `m`-bit protocol solves `INDEX_m` with
error `0` and message length `m`. -/
theorem trivial_oneWay_index_witness (m : ℕ) :
    ∃ π : PublicCoinOneWay (BitString m) (Fin m) Bool,
      π.SolvesFun 0 (indexFun m) ∧ π.MsgLenLE m := by
  let p : OneWayProtocol (BitString m) (Fin m) Bool := ⟨m, id, fun x i => x i⟩
  refine ⟨PMF.pure p, ?_, ?_⟩
  · intro x i
    unfold PublicCoinOneWay.errorProbFun
    rw [RandomizedCost.errorProb_pure]
    simp [OneWayProtocol.randomizedCost, OneWayProtocol.run, indexFun, p]
  · intro q hq
    rw [(PMF.mem_support_pure_iff _ _).1 hq]

end Papers.arxiv_2604_21922
