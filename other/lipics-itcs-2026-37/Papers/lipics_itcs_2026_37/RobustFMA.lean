module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Yang Hu, and Hanlin Ren, "New
   Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String",
   lipics-itcs-2026-37, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_37.Defs

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_37.RectangleBound

/-!
# Robust FMA Communication Lower Bound for XOR-Missing-String (Lemma 8)

This module proves **Lemma 8** (Sections 1.3–1.4): for `n ≥ 1`, `1 ≤ m`, and any robust FMA
communication protocol `P` of complexity `C ≥ 1` attempting to solve `XOR-Missing-String(n, m)`
(with optional auxiliary finite spaces `U, V`), the fraction of inputs that `P` solves is at most
`2 ^ (-m / (36 * C) + 3 * n + C + 5) = 2 ^ (-Ω(m / C) + O(C + n))`.

## Main results

- `lemma8_robust_fma_lower_bound_aux`: auxiliary-space version used both for Lemma 8 and for the
  robust `MA_E` diagonalization in Theorem 7.
- `lemma8_robust_fma_lower_bound`: exact statement of Lemma 8 on `XorList n m × XorList n m`.
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.Communication Cslib.Probability Finset

/-- Auxiliary-space lift of `XOR-Missing-String(n, m)` to
`(XorList n m × U) × (XorList n m × V)`. -/
def xorMissingStringAux (n m : ℕ) (U V : Type*) :
    SearchProblem (XorList n m × U) (XorList n m × V) (BitString n) where
  valid := {pq | (xorMissingString n m).rel pq.1.1 pq.2.1.1 pq.2.2}

/-- Semantic characterization of `xorMissingStringAux.rel`. -/
theorem xorMissingStringAux_rel_iff {n m : ℕ} {U V : Type*}
    (p : XorList n m × U) (q : XorList n m × V) (s : BitString n) :
    (xorMissingStringAux n m U V).rel p q s ↔ (xorMissingString n m).rel p.1 q.1 s :=
  Iff.rfl

/-- Helper: `Real.exp (-x) ≤ 2 ^ (-x)` for `0 ≤ x`. -/
private theorem exp_neg_le_two_rpow_neg_fma {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow : (2 : ℝ) ^ x ≤ (Real.exp 1) ^ x := Real.rpow_le_rpow (by norm_num) h2e hx
  rw [← Real.exp_mul, one_mul] at hpow
  rw [Real.exp_neg, Real.rpow_neg (by norm_num)]
  exact inv_anti₀ (by positivity) hpow

/-- Amplified deterministic verifier repeating `P.verifier π` independently `t` times and taking a
strict majority vote for accepting `w`. -/
private noncomputable def fmaAmpVer {X Y O : Type*} (P : FMACommProtocol X Y O) (t : ℕ)
    (π : BitString P.proofBits) (w : O) (R : Fin t → BitString P.randBits) : Protocol X Y Bool := by
  classical
  exact Protocol.runAll (fun j : Fin t => P.verifier π (R j)) fun outs =>
    decide (t < 2 * (Finset.univ.filter fun j : Fin t => outs j = some w).card)

private theorem fmaAmpVer_depth_le {X Y O : Type*} (P : FMACommProtocol X Y O)
    (t : ℕ) (π : BitString P.proofBits) (w : O) (R : Fin t → BitString P.randBits) :
    (fmaAmpVer P t π w R).depth ≤ t * P.commBits := by
  classical
  exact Protocol.depth_runAll_le fun j => P.depth_le π (R j)

/-- Amplified acceptance probability of `(π, w)` on `(p, q)` over `t` independent runs. -/
private noncomputable def fmaAmpProb {X Y O : Type*} (P : FMACommProtocol X Y O)
    (t : ℕ) (p : X) (q : Y) (π : BitString P.proofBits) (w : O) : ℝ :=
  ((Finset.univ.filter fun R : Fin t → BitString P.randBits =>
      (fmaAmpVer P t π w R).run p q = true).card : ℝ) /
    (Fintype.card (Fin t → BitString P.randBits) : ℝ)

private theorem fmaAmpProb_nonneg {X Y O : Type*} (P : FMACommProtocol X Y O)
    (t : ℕ) (p : X) (q : Y) (π : BitString P.proofBits) (w : O) :
    0 ≤ fmaAmpProb P t p q π w := by
  unfold fmaAmpProb
  positivity

private theorem fmaAmp_mean {X Y O : Type*} (P : FMACommProtocol X Y O)
    (p : X) (q : Y) (π : BitString P.proofBits) (w : O)
    [∀ r, Decidable ((P.verifier π r).run p q = some w)] :
    ∑ r : BitString P.randBits,
      ((PMF.uniformOfFintype (BitString P.randBits)) r).toReal *
        (if (P.verifier π r).run p q = some w then (1 : ℝ) else 0) =
      P.acceptProb p q π w := by
  classical
  rw [FMACommProtocol.acceptProb_eq_card_div]
  simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    BitString.card, ← Finset.mul_sum, inv_mul_eq_div]
  rw [Finset.sum_boole, Nat.cast_pow, Nat.cast_ofNat]

private theorem fmaAmp_complete {X Y O : Type*} (P : FMACommProtocol X Y O)
    {t : ℕ} (ht_ge : 18 ≤ t) (p : X) (q : Y) (π : BitString P.proofBits) (w : O)
    (hacc : (2 : ℝ) / 3 ≤ P.acceptProb p q π w) :
    (1 : ℝ) / 2 ≤ fmaAmpProb P t p q π w := by
  classical
  let u := PMF.uniformOfFintype (BitString P.randBits)
  let score : BitString P.randBits → ℝ :=
    fun r => if (P.verifier π r).run p q = some w then 1 else 0
  have hmean : ∑ r : BitString P.randBits, (u r).toReal * score r = P.acceptProb p q π w :=
    fmaAmp_mean P p q π w
  have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin t => u) (fun _ => score)
    (fun _ r _ => by dsimp only [score]; split_ifs <;> constructor <;> norm_num)
    (γ := (1 : ℝ) / 6) (by norm_num)
  let failSet : Finset (Fin t → BitString P.randBits) :=
    Finset.univ.filter fun R => (fmaAmpVer P t π w R).run p q = false
  have hfail_sub : (failSet : Set (Fin t → BitString P.randBits)) ⊆
      {R | ∑ j : Fin t, score (R j) ≤
        (∑ _j : Fin t, ∑ r : BitString P.randBits, (u r).toReal * score r) -
          (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6)} := by
    intro R hR
    have hf : (fmaAmpVer P t π w R).run p q = false := (Finset.mem_filter.mp hR).2
    simp only [fmaAmpVer, Protocol.run_runAll, decide_eq_false_iff_not, not_lt] at hf
    have hsc : ∑ j : Fin t, score (R j) =
        ((Finset.univ.filter fun j : Fin t =>
          (P.verifier π (R j)).run p q = some w).card : ℝ) := by
      dsimp only [score]
      rw [Finset.sum_boole]
    have hsc_le : ∑ j : Fin t, score (R j) ≤ (t : ℝ) / 2 := by
      rw [hsc]
      have : (2 : ℝ) * ((Finset.univ.filter fun j : Fin t =>
          (P.verifier π (R j)).run p q = some w).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hf
      linarith
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    nlinarith
  have hfail_le : (failSet.card : ℝ) / (Fintype.card (Fin t → BitString P.randBits) : ℝ) ≤
      (1 : ℝ) / 2 := by
    have hmeas :
        ((PMF.pi fun _ : Fin t => u).toOuterMeasure
          (failSet : Set (Fin t → BitString P.randBits))).toReal =
          (failSet.card : ℝ) / (Fintype.card (Fin t → BitString P.randBits) : ℝ) := by
      rw [PMF.pi_uniformOfFintype, PMF.toOuterMeasure_apply_finset]
      simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
    rw [← hmeas]
    have hne_top : (PMF.pi fun _ : Fin t => u).toOuterMeasure
        {R | ∑ j : Fin t, score (R j) ≤
          (∑ _j : Fin t, ∑ r : BitString P.randBits, (u r).toReal * score r) -
            (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6)} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (((PMF.pi fun _ : Fin t => u).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
          ((PMF.toOuterMeasure_apply_eq_one_iff (p := PMF.pi fun _ : Fin t => u)
            (s := Set.univ)).mpr (Set.subset_univ _)))
    have h1 := (ENNReal.toReal_mono hne_top
      ((PMF.pi fun _ : Fin t => u).toOuterMeasure.mono hfail_sub)).trans hhoeff
    have h2 : Real.exp (-2 * (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6) ^ 2) ≤ (1 : ℝ) / 2 := by
      rw [Fintype.card_fin]
      have hexp_le : -2 * (t : ℝ) * ((1 : ℝ) / 6) ^ 2 ≤ -1 := by
        have htR : (18 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
        linarith
      calc Real.exp (-2 * (t : ℝ) * ((1 : ℝ) / 6) ^ 2)
          ≤ Real.exp (-1) := Real.exp_le_exp.mpr hexp_le
        _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := exp_neg_le_two_rpow_neg_fma (by norm_num)
        _ = (1 : ℝ) / 2 := by norm_num
    exact h1.trans h2
  have hcomp :
      (Finset.univ.filter fun R : Fin t → BitString P.randBits =>
        (fmaAmpVer P t π w R).run p q = true).card + failSet.card =
        Fintype.card (Fin t → BitString P.randBits) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t → BitString P.randBits)))
      (p := fun R => (fmaAmpVer P t π w R).run p q = true)
    simpa only [failSet, Bool.not_eq_true, Finset.card_univ] using h
  have hposR : (0 : ℝ) < (Fintype.card (Fin t → BitString P.randBits) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcompR :
      ((Finset.univ.filter fun R : Fin t → BitString P.randBits =>
        (fmaAmpVer P t π w R).run p q = true).card : ℝ) + (failSet.card : ℝ) =
        (Fintype.card (Fin t → BitString P.randBits) : ℝ) := by exact_mod_cast hcomp
  unfold fmaAmpProb
  have hdiv_add :
      ((Finset.univ.filter fun R : Fin t → BitString P.randBits =>
        (fmaAmpVer P t π w R).run p q = true).card : ℝ) /
        (Fintype.card (Fin t → BitString P.randBits) : ℝ) +
      (failSet.card : ℝ) / (Fintype.card (Fin t → BitString P.randBits) : ℝ) = 1 := by
    rw [← add_div, hcompR, div_self hposR.ne']
  linarith

private theorem fmaAmp_sound {X Y O : Type*} (P : FMACommProtocol X Y O)
    (t : ℕ) (p : X) (q : Y) (π : BitString P.proofBits) (w : O)
    (hle3 : P.acceptProb p q π w ≤ (1 : ℝ) / 3) :
    fmaAmpProb P t p q π w ≤ (2 : ℝ) ^ (-(t : ℝ) / 18) := by
  classical
  let u := PMF.uniformOfFintype (BitString P.randBits)
  let score : BitString P.randBits → ℝ :=
    fun r => if (P.verifier π r).run p q = some w then 1 else 0
  have hmean : ∑ r : BitString P.randBits, (u r).toReal * score r = P.acceptProb p q π w :=
    fmaAmp_mean P p q π w
  have hhoeff := PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin t => u) (fun _ => score)
    (fun _ r _ => by dsimp only [score]; split_ifs <;> constructor <;> norm_num)
    (γ := (1 : ℝ) / 6) (by norm_num)
  let accSet : Finset (Fin t → BitString P.randBits) :=
    Finset.univ.filter fun R => (fmaAmpVer P t π w R).run p q = true
  have hacc_sub : (accSet : Set (Fin t → BitString P.randBits)) ⊆
      {R | (∑ _j : Fin t, ∑ r : BitString P.randBits, (u r).toReal * score r) +
          (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6) ≤ ∑ j : Fin t, score (R j)} := by
    intro R hR
    have ht' : (fmaAmpVer P t π w R).run p q = true := (Finset.mem_filter.mp hR).2
    simp only [fmaAmpVer, Protocol.run_runAll, decide_eq_true_eq] at ht'
    have hsc : ∑ j : Fin t, score (R j) =
        ((Finset.univ.filter fun j : Fin t =>
          (P.verifier π (R j)).run p q = some w).card : ℝ) := by
      dsimp only [score]
      rw [Finset.sum_boole]
    have hsc_ge : (t : ℝ) / 2 ≤ ∑ j : Fin t, score (R j) := by
      rw [hsc]
      have : (t : ℝ) < (2 : ℝ) * ((Finset.univ.filter fun j : Fin t =>
          (P.verifier π (R j)).run p q = some w).card : ℝ) := by exact_mod_cast ht'
      linarith
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    nlinarith
  have hmeas :
      ((PMF.pi fun _ : Fin t => u).toOuterMeasure
        (accSet : Set (Fin t → BitString P.randBits))).toReal = fmaAmpProb P t p q π w := by
    rw [PMF.pi_uniformOfFintype, PMF.toOuterMeasure_apply_finset]
    simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv, fmaAmpProb, accSet]
  rw [← hmeas]
  have hne_top : (PMF.pi fun _ : Fin t => u).toOuterMeasure
      {R | (∑ _j : Fin t, ∑ r : BitString P.randBits, (u r).toReal * score r) +
          (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6) ≤ ∑ j : Fin t, score (R j)} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (((PMF.pi fun _ : Fin t => u).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
        ((PMF.toOuterMeasure_apply_eq_one_iff (p := PMF.pi fun _ : Fin t => u)
          (s := Set.univ)).mpr (Set.subset_univ _)))
  have h1 := (ENNReal.toReal_mono hne_top
    ((PMF.pi fun _ : Fin t => u).toOuterMeasure.mono hacc_sub)).trans hhoeff
  have hexp_eq : -2 * (Fintype.card (Fin t) : ℝ) * ((1 : ℝ) / 6) ^ 2 = -((t : ℝ) / 18) := by
    rw [Fintype.card_fin]
    ring
  rw [hexp_eq] at h1
  have h2 := exp_neg_le_two_rpow_neg_fma (x := (t : ℝ) / 18) (by positivity)
  conv_rhs at h2 => rw [← neg_div]
  exact h1.trans h2

/-- Abstract pigeonhole averaging step for Lemma 8: if every `a ∈ S` admits some `b` with
`g a b ≥ 1 / 2` and `g ≥ 0`, then some fixed `b` achieves `∑ a, g a b ≥ |S| / (2 * |β|)`. -/
private theorem sum_pigeonhole_exists {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (S : Finset α) (g : α → β → ℝ) (hg : ∀ a b, 0 ≤ g a b)
    (hS : ∀ a ∈ S, ∃ b, (1 : ℝ) / 2 ≤ g a b) :
    ∃ b : β, (1 : ℝ) / 2 * (S.card : ℝ) ≤ (Fintype.card β : ℝ) * ∑ a : α, g a b := by
  have hsum_all : (1 : ℝ) / 2 * (S.card : ℝ) ≤ ∑ b : β, ∑ a : α, g a b := by
    rw [Finset.sum_comm]
    calc (1 : ℝ) / 2 * (S.card : ℝ)
        = ∑ _a ∈ S, ((1 : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ S, ∑ b : β, g a b := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨b, hb⟩ := hS a ha
          exact hb.trans (Finset.single_le_sum (fun b' _ => hg a b') (Finset.mem_univ b))
      _ ≤ ∑ a : α, ∑ b : β, g a b :=
          Finset.sum_le_univ_sum_of_nonneg fun a => Finset.sum_nonneg fun b _ => hg a b
  by_contra hall
  push Not at hall
  have hlt : ∑ b : β, (Fintype.card β : ℝ) * ∑ a : α, g a b <
      ∑ _b : β, (1 : ℝ) / 2 * (S.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => hall b
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have hpos : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos (α := β)
  nlinarith

/-- Generalized **Lemma 8** with arbitrary finite nonempty auxiliary spaces `U, V`: for `n ≥ 1`,
`1 ≤ m`, and any robust FMA communication protocol `P` of complexity `C ≥ 1`, the fraction of
inputs `(p, q)` that `P` solves is at most `2 ^ (-m / (36 * C) + 3 * n + C + 5)`. -/
theorem lemma8_robust_fma_lower_bound_aux {n m : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P : FMACommProtocol (XorList n m × U) (XorList n m × V) (BitString n))
    (hC : 1 ≤ P.complexity)
    (hrob : P.IsRobust (xorMissingStringAux n m U V)) :
    (((by classical exact (Finset.univ.filter fun pq : (XorList n m × U) × (XorList n m × V) =>
        P.SolvesAt (xorMissingStringAux n m U V) pq.1 pq.2).card) : ℕ) : ℝ) /
      (Fintype.card ((XorList n m × U) × (XorList n m × V)) : ℝ) ≤
      (2 : ℝ) ^ (-(m : ℝ) / (36 * (P.complexity : ℝ)) + 3 * (n : ℝ) + (P.complexity : ℝ) + 5) := by
  classical
  let f := xorMissingStringAux n m U V
  let Dom := (XorList n m × U) × (XorList n m × V)
  let solvedSet : Finset Dom := Finset.univ.filter fun pq => P.SolvesAt f pq.1 pq.2
  let α : ℝ := (solvedSet.card : ℝ) / (Fintype.card Dom : ℝ)
  have hDom_pos : (0 : ℝ) < (Fintype.card Dom : ℝ) := by exact_mod_cast Fintype.card_pos (α := Dom)
  have hDom_card : Fintype.card Dom = 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V := by
    dsimp only [Dom]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, XorList.card]
    have h1 : 2 ^ (n * m) * 2 ^ (n * m) = 2 ^ (2 * n * m) := by
      rw [← Nat.pow_add]
      congr 1
      ring
    calc 2 ^ (n * m) * Fintype.card U * (2 ^ (n * m) * Fintype.card V)
        = (2 ^ (n * m) * 2 ^ (n * m)) * Fintype.card U * Fintype.card V := by ring
      _ = 2 ^ (2 * n * m) * Fintype.card U * Fintype.card V := by rw [h1]
  have hα_le_one : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hDom_pos]
    exact_mod_cast Finset.card_le_univ solvedSet
  -- Trivial regime `m < 36 * P.complexity`: the RHS is at least `1 ≥ α`.
  by_cases hsmall_m : m < 36 * P.complexity
  · have hpos_exp : 0 ≤ -(m : ℝ) / (36 * (P.complexity : ℝ)) + 3 * (n : ℝ) +
        (P.complexity : ℝ) + 5 := by
      have hC_pos : (0 : ℝ) < 36 * (P.complexity : ℝ) := by positivity
      have hdiv : (m : ℝ) / (36 * (P.complexity : ℝ)) ≤ 1 := by
        rw [div_le_one hC_pos]
        exact_mod_cast hsmall_m.le
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hCR : (1 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast hC
      linarith [show -(m : ℝ) / (36 * (P.complexity : ℝ)) =
        -((m : ℝ) / (36 * (P.complexity : ℝ))) from neg_div _ _]
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / (36 * (P.complexity : ℝ)) + 3 * (n : ℝ) +
        (P.complexity : ℝ) + 5) :=
      Real.one_le_rpow (by norm_num) hpos_exp
    exact hα_le_one.trans h1le
  -- Main regime: `36 * P.complexity ≤ m`, so `t := m / (2 * P.complexity) ≥ 18`.
  have hbig_m : 36 * P.complexity ≤ m := not_lt.mp hsmall_m
  let t : ℕ := m / (2 * P.complexity)
  have ht_ge : 18 ≤ t := by
    have h1 : 18 * (2 * P.complexity) ≤ m := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have htC_le : t * P.complexity ≤ m / 2 := by
    have h1 : t * (2 * P.complexity) ≤ m := Nat.div_mul_le_self m (2 * P.complexity)
    have h2 : 2 * (t * P.complexity) = t * (2 * P.complexity) := by ring
    omega
  have hamp_complete : ∀ p q π w, (2 : ℝ) / 3 ≤ P.acceptProb p q π w →
      (1 : ℝ) / 2 ≤ fmaAmpProb P t p q π w :=
    fun p q π w hacc => fmaAmp_complete P ht_ge p q π w hacc
  have hamp_sound : ∀ p q π w, ¬f.rel p q w →
      fmaAmpProb P t p q π w ≤ (2 : ℝ) ^ (-(t : ℝ) / 18) :=
    fun p q π w hnot => fmaAmp_sound P t p q π w (hrob p q π w hnot)
  -- Pigeonhole over `(π, w)` to pick `(πStar, wStar)` with large average acceptance.
  have hex_pw : ∃ pw : BitString P.proofBits × BitString n,
      (1 : ℝ) / 2 * (solvedSet.card : ℝ) ≤
        ((2 : ℝ) ^ (P.proofBits + n)) * ∑ pq : Dom, fmaAmpProb P t pq.1 pq.2 pw.1 pw.2 := by
    have hcard_pw : (Fintype.card (BitString P.proofBits × BitString n) : ℝ) =
        (2 : ℝ) ^ (P.proofBits + n) := by
      rw [Fintype.card_prod, BitString.card, BitString.card, ← Nat.pow_add]
      norm_cast
    obtain ⟨pw, hpw⟩ := sum_pigeonhole_exists solvedSet
      (fun (pq : Dom) (pw : BitString P.proofBits × BitString n) =>
        fmaAmpProb P t pq.1 pq.2 pw.1 pw.2)
      (fun _ _ => fmaAmpProb_nonneg P t _ _ _ _)
      (fun pq hpq => by
        obtain ⟨π, w, _, hacc⟩ := (Finset.mem_filter.mp hpq).2
        exact ⟨(π, w), hamp_complete pq.1 pq.2 π w hacc⟩)
    exact ⟨pw, hcard_pw ▸ hpw⟩
  obtain ⟨⟨πStar, wStar⟩, hpwStar⟩ := hex_pw
  -- Bound `Pr_{(p, q), R}[V' = true ∧ ¬f.rel p q wStar]` from above by `2 ^ (-t / 18)`.
  let Coins := Fin t → BitString P.randBits
  have hCoins_pos : (0 : ℝ) < (Fintype.card Coins : ℝ) := by exact_mod_cast Fintype.card_pos
  let badAcc (R : Coins) : ℕ :=
    (Finset.univ.filter fun pq : Dom =>
      (fmaAmpVer P t πStar wStar R).run pq.1 pq.2 = true ∧ ¬f.rel pq.1 pq.2 wStar).card
  let totAcc (R : Coins) : ℕ :=
    (Finset.univ.filter fun pq : Dom => (fmaAmpVer P t πStar wStar R).run pq.1 pq.2 = true).card
  have hbad_upper :
      (∑ R : Coins, (badAcc R : ℝ)) / ((Fintype.card Coins : ℝ) * (Fintype.card Dom : ℝ)) ≤
        (2 : ℝ) ^ (-(t : ℝ) / 18) := by
    have hswap : (∑ R : Coins, (badAcc R : ℝ)) =
        ∑ pq : Dom, if ¬f.rel pq.1 pq.2 wStar then
          (Fintype.card Coins : ℝ) * fmaAmpProb P t pq.1 pq.2 πStar wStar else 0 := by
      have h1 : ∀ R : Coins, (badAcc R : ℝ) =
          ∑ pq : Dom, if (fmaAmpVer P t πStar wStar R).run pq.1 pq.2 = true ∧ ¬f.rel pq.1 pq.2 wStar
            then (1 : ℝ) else 0 := by
        intro R
        dsimp only [badAcc]
        rw [Finset.sum_boole]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pq _ => ?_
      by_cases hnot : ¬f.rel pq.1 pq.2 wStar
      · simp only [hnot, fmaAmpProb, Coins]
        rw [mul_div_cancel₀ _ hCoins_pos.ne', Finset.sum_boole]
        congr 2
        ext R
        simp
      · simp [hnot]
    rw [hswap, div_le_iff₀ (mul_pos hCoins_pos hDom_pos)]
    calc ∑ pq : Dom, (if ¬f.rel pq.1 pq.2 wStar then
            (Fintype.card Coins : ℝ) * fmaAmpProb P t pq.1 pq.2 πStar wStar else 0)
        ≤ ∑ _pq : Dom, (Fintype.card Coins : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 18) := by
          refine Finset.sum_le_sum fun pq _ => ?_
          by_cases hnot : ¬f.rel pq.1 pq.2 wStar
          · simp only [hnot]
            exact mul_le_mul_of_nonneg_left (hamp_sound pq.1 pq.2 πStar wStar hnot) hCoins_pos.le
          · simp only [hnot, ite_false]
            positivity
      _ = (2 : ℝ) ^ (-(t : ℝ) / 18) * ((Fintype.card Coins : ℝ) * (Fintype.card Dom : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  -- Bound `badAcc R` from below for EVERY `R` using Lemma 17 on the leaf partition of `fmaAmpVer`.
  have hbad_lower_each : ∀ R : Coins,
      (totAcc R : ℝ) -
        (2 : ℝ) ^ (t * P.complexity) *
          ((2 ^ (2 * n * m - m + 2) * Fintype.card U * Fintype.card V : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (2 * n + 2) * (badAcc R : ℝ) := by
    intro R
    let proto := fmaAmpVer P t πStar wStar R
    let A_l (i : Fin proto.leafCount) : Finset (XorList n m × U) :=
      Finset.univ.filter fun p => p ∈ proto.leafAlice i
    let B_l (i : Fin proto.leafCount) : Finset (XorList n m × V) :=
      Finset.univ.filter fun q => q ∈ proto.leafBob i
    let trueLeaves : Finset (Fin proto.leafCount) :=
      Finset.univ.filter fun i => proto.leafOutput i = true
    have htot_eq : totAcc R = ∑ i ∈ trueLeaves, (A_l i).card * (B_l i).card := by
      have h1 : totAcc R = ∑ pq : Dom,
          if proto.run pq.1 pq.2 = true then 1 else 0 := by
        dsimp only [totAcc]
        rw [Finset.card_filter]
      have h2 : ∑ pq : Dom, (if proto.run pq.1 pq.2 = true then (1 : ℕ) else 0) =
          ∑ i : Fin proto.leafCount,
            ∑ p ∈ A_l i, ∑ q ∈ B_l i, if proto.run p q = true then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        exact proto.sum_eq_sum_leaves (fun p q => if proto.run p q = true then 1 else 0)
      rw [h1, h2]
      have h3 : ∀ i : Fin proto.leafCount,
          (∑ p ∈ A_l i, ∑ q ∈ B_l i, if proto.run p q = true then (1 : ℕ) else 0) =
            if proto.leafOutput i = true then (A_l i).card * (B_l i).card else 0 := by
        intro i
        have hconst : ∀ p ∈ A_l i, ∀ q ∈ B_l i, proto.run p q = proto.leafOutput i :=
          fun p hp q hq => proto.run_eq_leafOutput (Finset.mem_filter.mp hp).2
            (Finset.mem_filter.mp hq).2
        calc ∑ p ∈ A_l i, ∑ q ∈ B_l i, (if proto.run p q = true then (1 : ℕ) else 0)
            = ∑ _p ∈ A_l i, ∑ _q ∈ B_l i,
                (if proto.leafOutput i = true then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by
                rw [hconst p hp q hq]
          _ = if proto.leafOutput i = true then (A_l i).card * (B_l i).card else 0 := by
              split_ifs <;> simp
      simp_rw [h3]
      rw [← Finset.sum_filter]
    have hbad_eq : badAcc R = ∑ i ∈ trueLeaves,
        ((A_l i ×ˢ B_l i).filter fun pq => ¬f.rel pq.1 pq.2 wStar).card := by
      have h1 : badAcc R = ∑ pq : Dom,
          if proto.run pq.1 pq.2 = true ∧ ¬f.rel pq.1 pq.2 wStar then 1 else 0 := by
        dsimp only [badAcc]
        rw [Finset.card_filter]
      have h2 : ∑ pq : Dom,
          (if proto.run pq.1 pq.2 = true ∧ ¬f.rel pq.1 pq.2 wStar then (1 : ℕ) else 0) =
          ∑ i : Fin proto.leafCount,
            ∑ p ∈ A_l i, ∑ q ∈ B_l i,
              if proto.run p q = true ∧ ¬f.rel p q wStar then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        exact proto.sum_eq_sum_leaves
          (fun p q => if proto.run p q = true ∧ ¬f.rel p q wStar then 1 else 0)
      rw [h1, h2]
      have h3 : ∀ i : Fin proto.leafCount,
          (∑ p ∈ A_l i, ∑ q ∈ B_l i,
            if proto.run p q = true ∧ ¬f.rel p q wStar then (1 : ℕ) else 0) =
            if proto.leafOutput i = true then
              ((A_l i ×ˢ B_l i).filter fun pq => ¬f.rel pq.1 pq.2 wStar).card
            else 0 := by
        intro i
        have hconst : ∀ p ∈ A_l i, ∀ q ∈ B_l i, proto.run p q = proto.leafOutput i :=
          fun p hp q hq => proto.run_eq_leafOutput (Finset.mem_filter.mp hp).2
            (Finset.mem_filter.mp hq).2
        calc ∑ p ∈ A_l i, ∑ q ∈ B_l i,
              (if proto.run p q = true ∧ ¬f.rel p q wStar then (1 : ℕ) else 0)
            = ∑ p ∈ A_l i, ∑ q ∈ B_l i,
                (if proto.leafOutput i = true ∧ ¬f.rel p q wStar then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by
                rw [hconst p hp q hq]
          _ = if proto.leafOutput i = true then
                ((A_l i ×ˢ B_l i).filter fun pq => ¬f.rel pq.1 pq.2 wStar).card
              else 0 := by
              by_cases ho : proto.leafOutput i = true
              · simp only [ho, true_and, ite_true, Finset.card_filter, Finset.sum_product]
              · simp [ho]
      simp_rw [h3]
      rw [← Finset.sum_filter]
    -- Split `trueLeaves` into large and small leaves.
    let thr : ℕ := 2 ^ (2 * n * m - m + 2) * Fintype.card U * Fintype.card V
    let lgL := trueLeaves.filter fun i => thr ≤ (A_l i).card * (B_l i).card
    let smL := trueLeaves.filter fun i => (A_l i).card * (B_l i).card < thr
    have htot_split : totAcc R =
        (∑ i ∈ lgL, (A_l i).card * (B_l i).card) + (∑ i ∈ smL, (A_l i).card * (B_l i).card) := by
      rw [htot_eq]
      have h := (Finset.sum_filter_add_sum_filter_not trueLeaves
        (fun i => thr ≤ (A_l i).card * (B_l i).card) (fun i => (A_l i).card * (B_l i).card)).symm
      simpa only [lgL, smL, not_le] using h
    have hlg_le : ∑ i ∈ lgL, (A_l i).card * (B_l i).card ≤ 2 ^ (2 * n + 2) * badAcc R := by
      rw [hbad_eq, Finset.mul_sum]
      calc ∑ i ∈ lgL, (A_l i).card * (B_l i).card
          ≤ ∑ i ∈ lgL, 2 ^ (2 * n + 2) *
              ((A_l i ×ˢ B_l i).filter fun pq => ¬f.rel pq.1 pq.2 wStar).card := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hbig : thr ≤ (A_l i).card * (B_l i).card := (Finset.mem_filter.mp hi).2
            obtain ⟨𝒜', ℬ', hA', hB', hcard', hbad'⟩ :=
              xorMissingString_rectangle_bound_aux hn hm (A_l i) (B_l i) hbig wStar
            have hsub : 𝒜' ×ˢ ℬ' ⊆ (A_l i ×ˢ B_l i).filter fun pq => ¬f.rel pq.1 pq.2 wStar := by
              intro pq hpq
              obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hA' hp, hB' hq⟩, hbad' pq.1 hp pq.2 hq⟩
            refine hcard'.trans (Nat.mul_le_mul_left _ ?_)
            calc 𝒜'.card * ℬ'.card = (𝒜' ×ˢ ℬ').card := (Finset.card_product _ _).symm
              _ ≤ ((A_l i ×ˢ B_l i).filter fun pq => ¬f.rel pq.1 pq.2 wStar).card :=
                Finset.card_le_card hsub
        _ ≤ ∑ i ∈ trueLeaves, 2 ^ (2 * n + 2) *
              ((A_l i ×ˢ B_l i).filter fun pq => ¬f.rel pq.1 pq.2 wStar).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hsm_le : ∑ i ∈ smL, (A_l i).card * (B_l i).card ≤ 2 ^ (t * P.complexity) * thr := by
      calc ∑ i ∈ smL, (A_l i).card * (B_l i).card
          ≤ ∑ _i ∈ smL, thr := Finset.sum_le_sum fun i hi => le_of_lt (Finset.mem_filter.mp hi).2
        _ = smL.card * thr := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ (t * P.complexity) * thr := by
            refine Nat.mul_le_mul_right _ ?_
            calc smL.card ≤ Fintype.card (Fin proto.leafCount) := Finset.card_le_univ _
              _ = proto.leafCount := Fintype.card_fin _
              _ ≤ 2 ^ proto.depth := proto.leafCount_le_two_pow_depth
              _ ≤ 2 ^ (t * P.commBits) := Nat.pow_le_pow_right (by decide)
                    (fmaAmpVer_depth_le P t _ _ _)
              _ ≤ 2 ^ (t * P.complexity) := Nat.pow_le_pow_right (by decide)
                    (Nat.mul_le_mul_left t (Nat.le_add_left P.commBits P.proofBits))
    have hnat_ineq : totAcc R ≤ 2 ^ (2 * n + 2) * badAcc R + 2 ^ (t * P.complexity) * thr := by
      omega
    have hreal_ineq : (totAcc R : ℝ) ≤
        (2 : ℝ) ^ (2 * n + 2) * (badAcc R : ℝ) + (2 : ℝ) ^ (t * P.complexity) * (thr : ℝ) := by
      exact_mod_cast hnat_ineq
    linarith
  -- Average `hbad_lower_each` over `R : Coins` and combine with `hbad_upper` and `hpwStar`.
  have htot_sum : (∑ R : Coins, (totAcc R : ℝ)) =
      (Fintype.card Coins : ℝ) * ∑ pq : Dom, fmaAmpProb P t pq.1 pq.2 πStar wStar := by
    have h1 : ∀ R : Coins, (totAcc R : ℝ) =
        ∑ pq : Dom, if (fmaAmpVer P t πStar wStar R).run pq.1 pq.2 = true then (1 : ℝ) else 0 := by
      intro R
      dsimp only [totAcc]
      rw [Finset.sum_boole]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pq _ => ?_
    simp only [fmaAmpProb, Coins]
    rw [mul_div_cancel₀ _ hCoins_pos.ne', Finset.sum_boole]
  have hcomb :
      (∑ pq : Dom, fmaAmpProb P t pq.1 pq.2 πStar wStar) / (Fintype.card Dom : ℝ) -
        (2 : ℝ) ^ (t * P.complexity) * (2 : ℝ) ^ (-(m : ℤ) + 2) ≤
        (2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ (-(t : ℝ) / 18) := by
    have hsum_ineq :
        (∑ R : Coins, (totAcc R : ℝ)) -
          (Fintype.card Coins : ℝ) * ((2 : ℝ) ^ (t * P.complexity) *
            ((2 ^ (2 * n * m - m + 2) * Fintype.card U * Fintype.card V : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (2 * n + 2) * (∑ R : Coins, (badAcc R : ℝ)) := by
      have h := Finset.sum_le_sum fun R (_ : R ∈ Finset.univ) => hbad_lower_each R
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum] at h
      exact h
    have hdiv := div_le_div_of_nonneg_right hsum_ineq (mul_pos hCoins_pos hDom_pos).le
    have hterm1 : (∑ R : Coins, (totAcc R : ℝ)) /
        ((Fintype.card Coins : ℝ) * (Fintype.card Dom : ℝ)) =
        (∑ pq : Dom, fmaAmpProb P t pq.1 pq.2 πStar wStar) / (Fintype.card Dom : ℝ) := by
      rw [htot_sum, mul_div_mul_left _ _ hCoins_pos.ne']
    have hterm2 :
        (Fintype.card Coins : ℝ) * ((2 : ℝ) ^ (t * P.complexity) *
          ((2 ^ (2 * n * m - m + 2) * Fintype.card U * Fintype.card V : ℕ) : ℝ)) /
          ((Fintype.card Coins : ℝ) * (Fintype.card Dom : ℝ)) =
          (2 : ℝ) ^ (t * P.complexity) * (2 : ℝ) ^ (-(m : ℤ) + 2) := by
      rw [mul_div_mul_left _ _ hCoins_pos.ne', hDom_card]
      have hUV_pos : (0 : ℝ) < (Fintype.card U : ℝ) * (Fintype.card V : ℝ) := by
        have hU : 0 < Fintype.card U := Fintype.card_pos
        have hV : 0 < Fintype.card V := Fintype.card_pos
        positivity
      push_cast
      have hm_le : m ≤ 2 * n * m := by nlinarith
      have hpow_ratio :
          (2 : ℝ) ^ (2 * n * m - m + 2) / (2 : ℝ) ^ (2 * n * m) = (2 : ℝ) ^ (-(m : ℤ) + 2) := by
        rw [← zpow_natCast (2 : ℝ) (2 * n * m - m + 2), ← zpow_natCast (2 : ℝ) (2 * n * m),
          ← zpow_sub₀ (by norm_num)]
        congr 1
        omega
      calc (2 : ℝ) ^ (t * P.complexity) *
            ((2 : ℝ) ^ (2 * n * m - m + 2) * (Fintype.card U : ℝ) * (Fintype.card V : ℝ)) /
            ((2 : ℝ) ^ (2 * n * m) * (Fintype.card U : ℝ) * (Fintype.card V : ℝ))
          = (2 : ℝ) ^ (t * P.complexity) *
              (((2 : ℝ) ^ (2 * n * m - m + 2) / (2 : ℝ) ^ (2 * n * m)) *
                (((Fintype.card U : ℝ) * (Fintype.card V : ℝ)) /
                 ((Fintype.card U : ℝ) * (Fintype.card V : ℝ)))) := by ring
        _ = (2 : ℝ) ^ (t * P.complexity) * (2 : ℝ) ^ (-(m : ℤ) + 2) := by
            rw [div_self hUV_pos.ne', mul_one, hpow_ratio]
    have hterm3 :
        (2 : ℝ) ^ (2 * n + 2) * (∑ R : Coins, (badAcc R : ℝ)) /
          ((Fintype.card Coins : ℝ) * (Fintype.card Dom : ℝ)) =
        (2 : ℝ) ^ (2 * n + 2) *
          ((∑ R : Coins, (badAcc R : ℝ)) /
            ((Fintype.card Coins : ℝ) * (Fintype.card Dom : ℝ))) := by ring
    rw [sub_div, hterm1, hterm2, hterm3] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_left hbad_upper (by positivity))
  -- Solve for `α` and simplify the exponents to `2 ^ (-m / (36 * C) + 3 * n + C + 5)`.
  have hα_bound : α ≤ (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) *
      ((2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ (-(t : ℝ) / 18) +
       (2 : ℝ) ^ (t * P.complexity) * (2 : ℝ) ^ (-(m : ℤ) + 2)) := by
    have havg : α ≤ (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) *
        ((∑ pq : Dom, fmaAmpProb P t pq.1 pq.2 πStar wStar) / (Fintype.card Dom : ℝ)) := by
      dsimp only [α]
      have h1 := div_le_div_of_nonneg_right hpwStar hDom_pos.le
      have h2 : (1 : ℝ) / 2 * (solvedSet.card : ℝ) / (Fintype.card Dom : ℝ) =
          (1 : ℝ) / 2 * ((solvedSet.card : ℝ) / (Fintype.card Dom : ℝ)) := by ring
      have h3 : (2 : ℝ) ^ (P.proofBits + n) *
            (∑ pq : Dom, fmaAmpProb P t pq.1 pq.2 πStar wStar) /
          (Fintype.card Dom : ℝ) =
          (2 : ℝ) ^ (P.proofBits + n) *
            ((∑ pq : Dom, fmaAmpProb P t pq.1 pq.2 πStar wStar) / (Fintype.card Dom : ℝ)) := by
        ring
      rw [h2, h3] at h1
      linarith
    have hpos_pre : (0 : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) := by positivity
    have hcomb' : (∑ pq : Dom, fmaAmpProb P t pq.1 pq.2 πStar wStar) / (Fintype.card Dom : ℝ) ≤
        (2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ (-(t : ℝ) / 18) +
        (2 : ℝ) ^ (t * P.complexity) * (2 : ℝ) ^ (-(m : ℤ) + 2) := by linarith
    exact havg.trans (mul_le_mul_of_nonneg_left hcomb' hpos_pre)
  -- Final exponent arithmetic: both terms are at most `2 ^ (-m / (36 C) + 3n + C + 4)`.
  let E : ℝ := -(m : ℝ) / (36 * (P.complexity : ℝ)) + 3 * (n : ℝ) + (P.complexity : ℝ) + 4
  have hp_le_C : (P.proofBits : ℝ) ≤ (P.complexity : ℝ) := by
    exact_mod_cast Nat.le_add_right P.proofBits P.commBits
  have ht_lower : (m : ℝ) / (2 * (P.complexity : ℝ)) - 1 ≤ (t : ℝ) := by
    have hdiv : m < (t + 1) * (2 * P.complexity) := by
      have h := Nat.lt_div_mul_add (a := m) (b := 2 * P.complexity) (by omega)
      dsimp only [t]
      linarith
    have hdivR : (m : ℝ) < ((t : ℝ) + 1) * (2 * (P.complexity : ℝ)) := by exact_mod_cast hdiv
    have h2C : (0 : ℝ) < 2 * (P.complexity : ℝ) := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ h2C]
    linarith
  have htermA :
      (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) * ((2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ (-(t : ℝ) / 18)) ≤
        (2 : ℝ) ^ E := by
    have hlhs :
        (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) *
          ((2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ (-(t : ℝ) / 18)) =
        (2 : ℝ) ^ (1 + ((P.proofBits + n : ℕ) : ℝ) + ((2 * n + 2 : ℕ) : ℝ) + (-(t : ℝ) / 18)) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) *
              ((2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ (-(t : ℝ) / 18))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((P.proofBits + n : ℕ) : ℝ) *
              ((2 : ℝ) ^ ((2 * n + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 18)) := by
            rw [Real.rpow_one, Real.rpow_natCast, Real.rpow_natCast]
        _ = (2 : ℝ) ^ (1 + ((P.proofBits + n : ℕ) : ℝ) + ((2 * n + 2 : ℕ) : ℝ) +
              (-(t : ℝ) / 18)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1
            ring
    rw [hlhs]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    dsimp only [E]
    push_cast
    have hdiv_eq : (m : ℝ) / (2 * (P.complexity : ℝ)) / 18 =
        (m : ℝ) / (36 * (P.complexity : ℝ)) := by ring
    have hneg_eq : -(m : ℝ) / (36 * (P.complexity : ℝ)) =
        -((m : ℝ) / (36 * (P.complexity : ℝ))) := neg_div _ _
    linarith
  have htermB :
      (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) *
        ((2 : ℝ) ^ (t * P.complexity) * (2 : ℝ) ^ (-(m : ℤ) + 2)) ≤ (2 : ℝ) ^ E := by
    have hlhs :
        (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) *
          ((2 : ℝ) ^ (t * P.complexity) * (2 : ℝ) ^ (-(m : ℤ) + 2)) =
        (2 : ℝ) ^ (1 + ((P.proofBits + n : ℕ) : ℝ) + ((t * P.complexity : ℕ) : ℝ) +
          ((-(m : ℤ) + 2 : ℤ) : ℝ)) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) *
              ((2 : ℝ) ^ (t * P.complexity) * (2 : ℝ) ^ (-(m : ℤ) + 2))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((P.proofBits + n : ℕ) : ℝ) *
              ((2 : ℝ) ^ ((t * P.complexity : ℕ) : ℝ) * (2 : ℝ) ^ ((-(m : ℤ) + 2 : ℤ) : ℝ)) := by
            rw [Real.rpow_one, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_intCast]
        _ = (2 : ℝ) ^ (1 + ((P.proofBits + n : ℕ) : ℝ) + ((t * P.complexity : ℕ) : ℝ) +
              ((-(m : ℤ) + 2 : ℤ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1
            ring
    rw [hlhs]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    dsimp only [E]
    push_cast
    have htC_real : (t : ℝ) * (P.complexity : ℝ) ≤ (m : ℝ) / 2 := by
      have h1 : 2 * (t * P.complexity) ≤ m := by omega
      have h2 : (2 : ℝ) * ((t : ℝ) * (P.complexity : ℝ)) ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hm_ratio : (m : ℝ) / (36 * (P.complexity : ℝ)) ≤ (m : ℝ) / 2 := by
      have h36 : (2 : ℝ) ≤ 36 * (P.complexity : ℝ) := by
        have : (1 : ℝ) ≤ (P.complexity : ℝ) := by exact_mod_cast hC
        linarith
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) h36
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hneg_eq : -(m : ℝ) / (36 * (P.complexity : ℝ)) =
        -((m : ℝ) / (36 * (P.complexity : ℝ))) := neg_div _ _
    linarith
  calc α ≤ (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) *
          ((2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ (-(t : ℝ) / 18) +
           (2 : ℝ) ^ (t * P.complexity) * (2 : ℝ) ^ (-(m : ℤ) + 2)) := hα_bound
    _ = (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) *
          ((2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ (-(t : ℝ) / 18)) +
        (2 : ℝ) * (2 : ℝ) ^ (P.proofBits + n) *
          ((2 : ℝ) ^ (t * P.complexity) * (2 : ℝ) ^ (-(m : ℤ) + 2)) := by ring
    _ ≤ (2 : ℝ) ^ E + (2 : ℝ) ^ E := add_le_add htermA htermB
    _ = (2 : ℝ) ^ (E + 1) := by
        conv_rhs => rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring
    _ = (2 : ℝ) ^ (-(m : ℝ) / (36 * (P.complexity : ℝ)) + 3 * (n : ℝ) +
          (P.complexity : ℝ) + 5) := by
        congr 1
        dsimp only [E]
        ring

/-- **Lemma 8** (Section 1.3): for `n ≥ 1`, `1 ≤ m`, and any robust FMA communication protocol `P`
of complexity `C ≥ 1` attempting to solve `XOR-Missing-String(n, m)`, the fraction of inputs
`(X, Y) ∈ XorList n m × XorList n m` that `P` solves is at most
`2 ^ (-m / (36 * C) + 3 * n + C + 5) = 2 ^ (-Ω(m / C) + O(C + n))`. -/
theorem lemma8_robust_fma_lower_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P : FMACommProtocol (XorList n m) (XorList n m) (BitString n))
    (hC : 1 ≤ P.complexity)
    (hrob : P.IsRobust (xorMissingString n m)) :
    (((by classical exact (Finset.univ.filter fun pq : XorList n m × XorList n m =>
        P.SolvesAt (xorMissingString n m) pq.1 pq.2).card) : ℕ) : ℝ) /
      (Fintype.card (XorList n m × XorList n m) : ℝ) ≤
      (2 : ℝ) ^ (-(m : ℝ) / (36 * (P.complexity : ℝ)) + 3 * (n : ℝ) + (P.complexity : ℝ) + 5) := by
  classical
  let P' : FMACommProtocol (XorList n m × Unit) (XorList n m × Unit) (BitString n) :=
    { proofBits := P.proofBits
      randBits := P.randBits
      commBits := P.commBits
      verifier := fun π r => (P.verifier π r).comap Prod.fst Prod.fst
      depth_le := fun π r => by simpa using P.depth_le π r }
  have hcomp : P'.complexity = P.complexity := rfl
  have hacc : ∀ p q π w, P'.acceptProb p q π w = P.acceptProb p.1 q.1 π w := by
    intro p q π w
    rw [FMACommProtocol.acceptProb_eq_card_div, FMACommProtocol.acceptProb_eq_card_div]
    congr 3
    ext r
    simp [P']
  have hrob' : P'.IsRobust (xorMissingStringAux n m Unit Unit) := by
    intro p q π w hnot
    rw [hacc]
    exact hrob p.1 q.1 π w hnot
  have haux := lemma8_robust_fma_lower_bound_aux hn hm P' (hcomp.symm ▸ hC) hrob'
  rw [hcomp] at haux
  have hcard_eq :
      (Finset.univ.filter fun pq : XorList n m × XorList n m =>
        P.SolvesAt (xorMissingString n m) pq.1 pq.2).card =
      (Finset.univ.filter fun pq : (XorList n m × Unit) × (XorList n m × Unit) =>
        P'.SolvesAt (xorMissingStringAux n m Unit Unit) pq.1 pq.2).card := by
    refine Finset.card_bij (fun pq _ => ((pq.1, ()), (pq.2, ())))
      (fun pq hpq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
        obtain ⟨π, w, hrel, ha⟩ := hpq
        refine ⟨π, w, hrel, ?_⟩
        rw [hacc]
        exact ha)
      (fun pq₁ _ pq₂ _ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 h.2.1)
      (fun ⟨⟨X, u⟩, ⟨Y, v⟩⟩ hmem => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        refine ⟨(X, Y), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨π, w, hrel, ha⟩ := hmem
          refine ⟨π, w, hrel, ?_⟩
          rw [← hacc (X, u) (Y, v) π w]
          exact ha
        · exact Prod.ext (Prod.ext rfl (Subsingleton.elim () u))
            (Prod.ext rfl (Subsingleton.elim () v)))
  have hdom_eq : Fintype.card ((XorList n m × Unit) × (XorList n m × Unit)) =
      Fintype.card (XorList n m × XorList n m) := by
    simp [Fintype.card_prod]
  have hnum_eq :
      ((by classical exact (Finset.univ.filter fun pq : XorList n m × XorList n m =>
          P.SolvesAt (xorMissingString n m) pq.1 pq.2).card) : ℕ) =
      ((by classical exact (Finset.univ.filter fun pq : (XorList n m × Unit) ×
          (XorList n m × Unit) =>
          P'.SolvesAt (xorMissingStringAux n m Unit Unit) pq.1 pq.2).card) : ℕ) := by
    have h1 : (by classical exact (Finset.univ.filter fun pq : XorList n m × XorList n m =>
        P.SolvesAt (xorMissingString n m) pq.1 pq.2).card) =
        (Finset.univ.filter fun pq : XorList n m × XorList n m =>
          P.SolvesAt (xorMissingString n m) pq.1 pq.2).card := rfl
    have h2 : (by classical exact (Finset.univ.filter fun pq : (XorList n m × Unit) ×
        (XorList n m × Unit) =>
        P'.SolvesAt (xorMissingStringAux n m Unit Unit) pq.1 pq.2).card) =
        (Finset.univ.filter fun pq : (XorList n m × Unit) × (XorList n m × Unit) =>
          P'.SolvesAt (xorMissingStringAux n m Unit Unit) pq.1 pq.2).card := rfl
    rw [h1, h2]
    exact hcard_eq
  rw [hnum_eq, ← hdom_eq]
  exact haux

end Papers.lipics_itcs_2026_37
