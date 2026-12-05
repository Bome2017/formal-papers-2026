module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Repeat
public import Papers.arxiv_2608_19158.QNCAmplify
public import Papers.arxiv_2608_19158.UniversalPromiseProblems

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Concentration
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Classical Estimation of Quantum Circuit Acceptance Probabilities

This module formalizes the threshold-scan acceptance-probability estimator of Section 8.1
(`claim:classical_estimation`, `oracle-implications.tex:26-35`) of `arXiv:2608.19158`, uniformly
supporting both the `PromiseBPP = PromiseBQP` (polynomial-time) and `PromiseQNC ⊆ PromiseQuasi`
(quasipolynomial-time) settings under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.cappedPow`, `Papers.arxiv_2608_19158.padQuasiCapped`: unary-capped
  quasipolynomial padding for polynomial-time simulation of `PromiseQuasi` subroutines.
* `Papers.arxiv_2608_19158.estGrid`, `classicalEstimateProg`, `pt_max_unary_one`: threshold-scan
  circuit acceptance probability estimator (`claim:classical_estimation`) and polynomial-time
  unary parameter bounds.

## Main results

* `Papers.arxiv_2608_19158.isPPTOn_classicalEstimateProg`, `classicalEstimateProg_error_le`:
  strict PPT and concentration bounds for `classicalEstimateProg`.
* `Papers.arxiv_2608_19158.claim_classical_estimation`: formal version of
  `claim:classical_estimation` under `PromiseBPP = PromiseBQP`.
* `Papers.arxiv_2608_19158.depth_qncAmplify_polylog`, `exists_qnc_decider_of_subset`:
  polylogarithmic depth preservation for `qncAmplify` and quasipolynomial-budget decider
  extraction from `PromiseQNC ⊆ PromiseQuasi`.
-/

public section

open scoped BigOperators ENNReal unitInterval
open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Binomial-Tail Hoeffding, Capped Quasipolynomial Padding, and List Helpers -/

private lemma binomTail_eq_coin_pi (k ℓ : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTail k ℓ p =
      ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦
          Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩)).toOuterMeasure
        {c : Fin k → Bool |
          (ℓ : ℝ) ≤ ∑ j : Fin k, ((c j).toNat : ℝ)}).toReal := by
  rw [binomTail_eq_sum, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsum_card : (∑ j : Fin k, ((c j).toNat : ℝ)) =
      ((Finset.univ.filter fun j : Fin k ↦ c j = true).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by cases c j <;> simp
  have hmem : (c ∈ {c : Fin k → Bool | (ℓ : ℝ) ≤ ∑ j : Fin k, ((c j).toNat : ℝ)}) ↔
      ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card := by
    simp only [Set.mem_ofPred_eq, hsum_card, Nat.cast_le]
  have hpi : ((Cslib.Probability.PMF.pi (fun _ : Fin k ↦
        Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩)) c).toReal =
      ∏ j : Fin k, if c j = true then p else 1 - p := by
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Cslib.Probability.PMF.coin_apply_toReal]
  by_cases h : ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card
  · rw [ite_eq_left h, ite_eq_left (hmem.mpr h), hpi]
  · rw [ite_eq_right h, ite_eq_right (mt hmem.mp h)]

/-- Elementary numerical bound `exp (-4) ≤ 1 / 3`. -/
lemma exp_neg_four_le : Real.exp (-4) ≤ 1 / 3 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 4) (by norm_num)]
  linarith [Real.add_one_le_exp (4 : ℝ)]

/-- Binomial tail lower bound for threshold amplification: when `p ≥ (m + 1/2) / E`,
`binomTail (8 * E ^ 2) (m * (8 * E)) p ≥ 2 / 3`. -/
lemma binomTail_ge_two_thirds {E m : ℕ} (hE : 2 ≤ E) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hge : ((m : ℝ) + 1 / 2) / (E : ℝ) ≤ p) :
    2 / 3 ≤ binomTail (8 * E ^ 2) (m * (8 * E)) p := by
  have hER : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  let q : PMF (Fin (8 * E ^ 2) → Bool) :=
    Cslib.Probability.PMF.pi fun _ : Fin (8 * E ^ 2) ↦
      Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩
  have hcoin_mean : ∀ _i : Fin (8 * E ^ 2),
      ∑ b : Bool, (Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩ b).toReal * (b.toNat : ℝ) = p :=
    fun _ ↦ by
      rw [Fintype.sum_bool]
      simp [Cslib.Probability.PMF.coin_apply_toReal]
  have hlow := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (fun _ : Fin (8 * E ^ 2) ↦ Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩)
    (fun _ b ↦ (b.toNat : ℝ))
    (fun _ b _ ↦ by cases b <;> norm_num) (γ := 1 / (2 * (E : ℝ))) (by positivity)
  have hmean : ∑ i : Fin (8 * E ^ 2),
      ∑ b : Bool, (Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩ b).toReal * (b.toNat : ℝ) =
      (8 * E ^ 2 : ℕ) * p := by
    rw [Finset.sum_congr rfl fun i _ ↦ hcoin_mean i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hmean, Fintype.card_fin] at hlow
  have hexp_eq : -2 * ((8 * E ^ 2 : ℕ) : ℝ) * (1 / (2 * (E : ℝ))) ^ 2 = -4 := by
    push_cast; field_simp [hER.ne']; ring
  rw [hexp_eq] at hlow
  have hcompl : (q.toOuterMeasure
      {c : Fin (8 * E ^ 2) → Bool |
        ((m * (8 * E) : ℕ) : ℝ) ≤ ∑ j : Fin (8 * E ^ 2), ((c j).toNat : ℝ)}ᶜ).toReal ≤
      Real.exp (-4) := by
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono q fun c hc ↦ ?_).trans hlow
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hc
    simp only [Set.mem_ofPred_eq]
    have hmul : ((m : ℝ) + 1 / 2) * (8 * (E : ℝ)) ≤ (8 * (E : ℝ) ^ 2) * p := by
      have := (div_le_iff₀ hER).mp hge
      nlinarith
    have hcast1 : ((m * (8 * E) : ℕ) : ℝ) = (m : ℝ) * (8 * (E : ℝ)) := by push_cast; ring
    have hcast2 : ((8 * E ^ 2 : ℕ) : ℝ) = 8 * (E : ℝ) ^ 2 := by push_cast; ring
    have hcast3 : ((8 * E ^ 2 : ℕ) : ℝ) * (1 / (2 * (E : ℝ))) = 4 * (E : ℝ) := by
      rw [hcast2]; field_simp [hER.ne']; ring
    rw [hcast3, hcast2]
    rw [hcast1] at hc
    linarith
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl q
    {c : Fin (8 * E ^ 2) → Bool |
      ((m * (8 * E) : ℕ) : ℝ) ≤ ∑ j : Fin (8 * E ^ 2), ((c j).toNat : ℝ)}
  rw [binomTail_eq_coin_pi _ _ hp0 hp1]
  change _ ≤ (q.toOuterMeasure _).toReal
  linarith [exp_neg_four_le]

/-- Binomial tail upper bound for threshold amplification: when `p ≤ (m - 1/2) / E`,
`binomTail (8 * E ^ 2) (m * (8 * E)) p ≤ 1 / 3`. -/
lemma binomTail_le_one_third {E m : ℕ} (hE : 2 ≤ E) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hle : p ≤ ((m : ℝ) - 1 / 2) / (E : ℝ)) :
    binomTail (8 * E ^ 2) (m * (8 * E)) p ≤ 1 / 3 := by
  have hER : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  let q : PMF (Fin (8 * E ^ 2) → Bool) :=
    Cslib.Probability.PMF.pi fun _ : Fin (8 * E ^ 2) ↦
      Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩
  have hcoin_mean : ∀ _i : Fin (8 * E ^ 2),
      ∑ b : Bool, (Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩ b).toReal * (b.toNat : ℝ) = p :=
    fun _ ↦ by
      rw [Fintype.sum_bool]
      simp [Cslib.Probability.PMF.coin_apply_toReal]
  have hhi := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
    (fun _ : Fin (8 * E ^ 2) ↦ Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩)
    (fun _ b ↦ (b.toNat : ℝ))
    (fun _ b _ ↦ by cases b <;> norm_num) (γ := 1 / (2 * (E : ℝ))) (by positivity)
  have hmean : ∑ i : Fin (8 * E ^ 2),
      ∑ b : Bool, (Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩ b).toReal * (b.toNat : ℝ) =
      (8 * E ^ 2 : ℕ) * p := by
    rw [Finset.sum_congr rfl fun i _ ↦ hcoin_mean i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hmean, Fintype.card_fin] at hhi
  have hexp_eq : -2 * ((8 * E ^ 2 : ℕ) : ℝ) * (1 / (2 * (E : ℝ))) ^ 2 = -4 := by
    push_cast; field_simp [hER.ne']; ring
  rw [hexp_eq] at hhi
  rw [binomTail_eq_coin_pi _ _ hp0 hp1]
  refine ((Cslib.Probability.PMF.toOuterMeasure_toReal_mono q fun c hc ↦ ?_).trans hhi).trans
    exp_neg_four_le
  simp only [Set.mem_ofPred_eq] at hc ⊢
  have hmul : (8 * (E : ℝ) ^ 2) * p ≤ ((m : ℝ) - 1 / 2) * (8 * (E : ℝ)) := by
    have := (le_div_iff₀ hER).mp hle
    nlinarith
  have hcast1 : ((m * (8 * E) : ℕ) : ℝ) = (m : ℝ) * (8 * (E : ℝ)) := by push_cast; ring
  have hcast2 : ((8 * E ^ 2 : ℕ) : ℝ) = 8 * (E : ℝ) ^ 2 := by push_cast; ring
  have hcast3 : ((8 * E ^ 2 : ℕ) : ℝ) * (1 / (2 * (E : ℝ))) = 4 * (E : ℝ) := by
    rw [hcast2]; field_simp [hER.ne']; ring
  rw [hcast3, hcast2]
  rw [hcast1] at hc
  linarith

/-- Capped unary power `min cap (a ^ e)` computable in polynomial time when `cap, a, e` are in
unary. -/
def cappedPow (cap a e : ℕ) : ℕ :=
  (fun acc ↦ min cap (acc * a))^[e] (min cap 1)

lemma cappedPow_eq (cap a e : ℕ) : cappedPow cap a e = min cap (a ^ e) := by
  unfold cappedPow
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    by_cases h : a ^ e ≤ cap
    · rw [min_eq_right h]
    · have hlt : cap < a ^ e := lt_of_not_ge h
      rw [min_eq_left hlt.le]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · cases e with
        | zero =>
          simp only [pow_zero] at hlt
          have h0 : cap = 0 := by omega
          subst h0; simp
        | succ e' => simp at hlt
      · have hle1 : cap ≤ cap * a := Nat.le_mul_of_pos_right cap ha
        have hle2 : cap ≤ a ^ e * a := le_trans hlt.le (Nat.le_mul_of_pos_right _ ha)
        rw [min_eq_left hle1, min_eq_left hle2]

/-- Polynomial-time computability of `cappedPow` on unary inputs. -/
theorem computableInPolyTime_cappedPow :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ cappedPow p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  let encP := encPair encUnary (encPair encUnary encUnary)
  let encS := encPair (encPair encUnary encUnary) encUnary
  have hmin : ComputableInPolyTime (fun q : ℕ × ℕ ↦ min q.1 q.2)
      (encPair encUnary encUnary) encUnary :=
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_le.comp ComputableInPolyTime.id')
      ComputableInPolyTime.id'.fst' ComputableInPolyTime.id'.snd').of_enc_eq fun q ↦ by
      by_cases h : q.1 ≤ q.2 <;> simp [h, le_of_not_ge]
  have hstep : ComputableInPolyTime
      (fun s : (ℕ × ℕ) × ℕ ↦ min s.1.1 (s.2 * s.1.2)) encS encUnary :=
    hmin.comp (ComputableInPolyTime.id'.fst'.fst'.prod
      (ComputableInPolyTime.unary_mul' ComputableInPolyTime.id'.snd'
        ComputableInPolyTime.id'.fst'.snd'))
  have hcap : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.1) encP encUnary :=
    ComputableInPolyTime.id'.fst'
  have hpar : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ (p.1, p.2.1))
      encP (encPair encUnary encUnary) :=
    hcap.prod ComputableInPolyTime.id'.snd'.fst'
  have hcnt : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.2.2) encP encUnary :=
    ComputableInPolyTime.id'.snd'.snd'
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ min p.1 1) encP encUnary :=
    hmin.comp (hcap.prod (ComputableInPolyTime.const 1))
  have hiter := ComputableInPolyTime.iterateWith
    (par := fun p : ℕ × ℕ × ℕ ↦ (p.1, p.2.1)) (count := fun p : ℕ × ℕ × ℕ ↦ p.2.2)
    (init := fun p : ℕ × ℕ × ℕ ↦ min p.1 1)
    (step := fun ca acc ↦ min ca.1 (acc * ca.2))
    hpar hcnt hinit hstep hcap.polyBounded
    (fun p i _ ↦ by
      rw [encUnary_apply, List.length_replicate]
      have : (fun acc ↦ min p.1 (acc * p.2.1))^[i] (min p.1 1) = cappedPow p.1 p.2.1 i := rfl
      rw [this, cappedPow_eq]
      exact min_le_left _ _)
  exact hiter.of_enc_eq fun p ↦ rfl

/-- Unary-budgeted quasipolynomial padding `encPair encBits encUnary (x, min B (quasiBound c |x|))`,
which equals `padQuasi c x` whenever `quasiBound c x.length ≤ B` and is polynomial-time computable
in `(x, B)`. -/
def padQuasiCapped (B c : ℕ) (x : List Bool) : List Bool :=
  encPair encBits encUnary (x, cappedPow B (x.length + 2) ((Nat.clog 2 (x.length + 2)) ^ c))

lemma padQuasiCapped_eq_padQuasi {B c : ℕ} {x : List Bool} (hB : quasiBound c x.length ≤ B) :
    padQuasiCapped B c x = padQuasi c x := by
  unfold padQuasiCapped
  rw [cappedPow_eq, ← quasiBound_eq, min_eq_right hB, padQuasi_eq]

/-- Polynomial-time computability of `padQuasiCapped` in `(x, B)`. -/
theorem computableInPolyTime_padQuasiCapped (c : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ ↦ padQuasiCapped p.2 c p.1)
      (encPair encBits encUnary) encBits := by
  let encP := encPair encBits encUnary
  have hx : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.1) encP encBits :=
    ComputableInPolyTime.id'.fst'
  have hB : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.2) encP encUnary :=
    ComputableInPolyTime.id'.snd'
  have hlen : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.1.length + 2) encP encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.length_bits.comp hx) (ComputableInPolyTime.const 2)
  have hlog : ComputableInPolyTime (fun p : List Bool × ℕ ↦ Nat.clog 2 (p.1.length + 2))
      encP encUnary := computableInPolyTime_clog2.comp hlen
  have hexp : ComputableInPolyTime (fun p : List Bool × ℕ ↦ (Nat.clog 2 (p.1.length + 2)) ^ c)
      encP encUnary := (ComputableInPolyTime.unary_pow c).comp hlog
  have hq := computableInPolyTime_cappedPow.comp (hB.prod (hlen.prod hexp))
  have hpair : ComputableInPolyTime
      (fun p : List Bool × ℕ ↦
        (p.1, cappedPow p.2 (p.1.length + 2) ((Nat.clog 2 (p.1.length + 2)) ^ c)))
      encP (encPair encBits encUnary) := hx.prod hq
  exact hpair.of_enc_eq fun _ ↦ rfl

private lemma sum_le_length_encList_unary (l : List ℕ) :
    l.sum ≤ (encList encUnary l).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.sum_cons, encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    omega

/-- Polynomial-time computability of summing a list of unary natural numbers. -/
theorem computableInPolyTime_listSum :
    ComputableInPolyTime (fun l : List ℕ ↦ l.sum) (encList encUnary) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 + p.2)
      (encPair encUnary encUnary) encUnary := by fun_prop
  have hlen : ComputableInPolyTime (fun l : List ℕ ↦ (encList encUnary l).length)
      (encList encUnary) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_eq (fun _ ↦ rfl))
  have hfold := ComputableInPolyTime.foldl'
    (list := fun l : List ℕ ↦ l) (init := fun _ : List ℕ ↦ 0) (step := fun a b ↦ a + b)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hstep hlen.polyBounded
    (fun l i _ ↦ by
      rw [encUnary_apply, List.length_replicate]
      have hsum_eq : (l.take i).foldl (· + ·) 0 = (l.take i).sum := by
        have hgen : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· + ·) acc = acc + xs.sum := fun xs ↦ by
          induction xs with
          | nil => intro acc; simp
          | cons a rest ih => intro acc; rw [List.foldl_cons, List.sum_cons, ih]; omega
        simpa using hgen (l.take i) 0
      rw [hsum_eq]
      have htake_sum : (l.take i).sum ≤ l.sum := by
        conv_rhs => rw [← List.take_append_drop i l]
        rw [List.sum_append]; omega
      exact htake_sum.trans (sum_le_length_encList_unary l))
  exact hfold.of_enc_eq fun l ↦ by
    apply congrArg encUnary
    have hgen : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· + ·) acc = acc + xs.sum := fun xs ↦ by
      induction xs with
      | nil => intro acc; simp
      | cons a rest ih => intro acc; rw [List.foldl_cons, List.sum_cons, ih]; omega
    simpa using (hgen l 0).symm

/-- Union bound for `List.mapM`: if each element `a ∈ l` fails `good a` with probability at most
`err`, then `l.mapM prog` fails `List.Forall₂ good l` with probability at most `l.length * err`. -/
theorem toOuterMeasure_mapM_bad_le {α β : Type} (prog : α → ProbComp β) (good : α → β → Prop)
    (l : List α) {err : ℝ} (herr : 0 ≤ err)
    (hstep : ∀ a ∈ l, ((ProbComp.eval (prog a)).toOuterMeasure {b | ¬ good a b}).toReal ≤ err) :
    ((ProbComp.eval (l.mapM prog)).toOuterMeasure {bs | ¬ List.Forall₂ good l bs}).toReal ≤
      (l.length : ℝ) * err := by
  induction l with
  | nil =>
    simp only [List.mapM_nil, ProbComp.eval_pure, List.length_nil, Nat.cast_zero, zero_mul]
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | cons a rest ih =>
    rw [List.mapM_cons, ProbComp.eval_bind]
    have h1 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (ProbComp.eval (prog a))
      (fun b ↦ ProbComp.eval (do let bs ← rest.mapM prog; pure (b :: bs)))
      {b | good a b} {bs | ¬ List.Forall₂ good (a :: rest) bs}
      (error := (rest.length : ℝ) * err) (by positivity)
      (fun b _ hb ↦ by
        simp only [Set.mem_ofPred_eq] at hb
        rw [ProbComp.eval_bind]
        have hmap : (ProbComp.eval (rest.mapM prog)).bind
            (fun bs ↦ ProbComp.eval (pure (b :: bs))) =
            (ProbComp.eval (rest.mapM prog)).map (b :: ·) := by
          simp only [ProbComp.eval_pure]; rfl
        rw [hmap, PMF.toOuterMeasure_map_apply]
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun bs hbs ↦ ?_).trans
          (ih fun x hx ↦ hstep x (List.mem_cons_of_mem a hx))
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.forall₂_cons, not_and] at hbs ⊢
        exact hbs hb)
    have hcompl : {b : β | good a b}ᶜ = {b : β | ¬ good a b} := rfl
    rw [hcompl] at h1
    have ha := hstep a (List.mem_cons_self ..)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Union bound for `OracleComp.replicate`: if one run fails `good` with probability at most `err`,
then `n` independent runs fail `∀ b ∈ bs, good b` with probability at most `n * err`. -/
theorem toOuterMeasure_replicate_bad_le {α : Type} (prog : ProbComp α) (good : α → Prop)
    (n : ℕ) {err : ℝ} (herr : 0 ≤ err)
    (hstep : ((ProbComp.eval prog).toOuterMeasure {a | ¬ good a}).toReal ≤ err) :
    ((ProbComp.eval (OracleComp.replicate n prog)).toOuterMeasure
      {as | ¬ ∀ a ∈ as, good a}).toReal ≤ (n : ℝ) * err := by
  induction n with
  | zero =>
    rw [OracleComp.replicate_zero, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
    simp
  | succ n ih =>
    rw [OracleComp.replicate_succ, ProbComp.eval_bind]
    have h1 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (ProbComp.eval prog)
      (fun a ↦ ProbComp.eval ((a :: ·) <$> OracleComp.replicate n prog))
      {a | good a} {as | ¬ ∀ x ∈ as, good x} (error := (n : ℝ) * err) (by positivity)
      (fun a _ ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha
        rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun rest hrest ↦ ?_).trans ih
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp,
          not_and] at hrest ⊢
        exact hrest ha)
    have hcompl : {a : α | good a}ᶜ = {a : α | ¬ good a} := rfl
    rw [hcompl] at h1
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

/-- Union-bound scaling: `E * (1/2) ^ (conf + ⌈log₂ E⌉) ≤ (1/2) ^ conf`. -/
lemma nat_mul_half_pow_clog_le (E conf : ℕ) :
    (E : ℝ) * (1 / 2 : ℝ) ^ (conf + Nat.clog 2 E) ≤ (1 / 2 : ℝ) ^ conf := by
  have hE : (E : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 E := by
    exact_mod_cast Nat.le_pow_clog one_lt_two E
  rw [pow_add]
  have hmul : (2 : ℝ) ^ Nat.clog 2 E * (1 / 2 : ℝ) ^ Nat.clog 2 E = 1 := by
    rw [← mul_pow]; norm_num
  calc (E : ℝ) * ((1 / 2 : ℝ) ^ conf * (1 / 2 : ℝ) ^ Nat.clog 2 E)
      ≤ (2 : ℝ) ^ Nat.clog 2 E * ((1 / 2 : ℝ) ^ conf * (1 / 2 : ℝ) ^ Nat.clog 2 E) := by
        gcongr
    _ = (1 / 2 : ℝ) ^ conf * ((2 : ℝ) ^ Nat.clog 2 E * (1 / 2 : ℝ) ^ Nat.clog 2 E) := by ring
    _ = (1 / 2 : ℝ) ^ conf := by rw [hmul, mul_one]

/-! ### Part 2: Generic Threshold-Scan Estimator (`claim:classical_estimation`) -/

/-- Number of threshold grid points `E = 2 * max invEps 1` used by `classicalEstimateProg`. -/
@[expose] def estGrid (invEps : ℕ) : ℕ := 2 * max invEps 1

lemma estGrid_eq (invEps : ℕ) : estGrid invEps = 2 * max invEps 1 := rfl

/-- Number of parallel amplification copies `k = 8 * E^2` used by `classicalEstimateProg`. -/
@[expose] def estAmpCopies (invEps : ℕ) : ℕ := 8 * (estGrid invEps) ^ 2

lemma estAmpCopies_eq (invEps : ℕ) : estAmpCopies invEps = 8 * (estGrid invEps) ^ 2 := rfl

/-- Number of majority-vote trials `R = (conf + ⌈log₂ E⌉ + 2) * 49` per grid point
(using inverse tolerance `7`, so `1/2 ± 1/7` strictly separates `2/3` from `1/3`). -/
@[expose] def estTestTrials (invEps conf : ℕ) : ℕ :=
  (conf + Nat.clog 2 (estGrid invEps) + 2) * 49

/-- Input type for `classicalEstimateProg`: `((C, x), (invEps, (conf, budget)))`. -/
abbrev EstCircIn := (LayeredCircuit × List Bool) × (ℕ × ℕ × ℕ)

/-- Canonical polynomial-time encoding for `EstCircIn`. -/
abbrev encEstCircIn : EstCircIn ↪ List Bool :=
  encPair (encPair encLayeredCircuit encBits) (encPair encUnary (encPair encUnary encUnary))

/-- Generic classical estimator for a layered quantum circuit's acceptance probability
(`claim:classical_estimation`): scans thresholds `m = 1, ..., E` using `qncAmplify` and a
`(2/3, 1/3)` circuit decider `dec`, returning `cnt ∈ {0, ..., E}` estimating `C.acceptProb x` by
`cnt / E` within `< 1 / invEps` with probability `≥ 1 - 2^{-conf}`. -/
def classicalEstimateProg (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool)
    (p : EstCircIn) : ProbComp ℕ :=
  let C := p.1.1
  let x := p.1.2
  let invEps := p.2.1
  let conf := p.2.2.1
  let budget := p.2.2.2
  let E := estGrid invEps
  let k := estAmpCopies invEps
  let R := estTestTrials invEps conf
  do
    let bs ← (List.range E).mapM fun idx ↦
      Bool.not <$> OracleComp.testProbabilityLT R 1 2
        (dec ((qncAmplify C x k ((idx + 1) * (8 * E)), []), budget))
    pure (bs.count true)

/-- `fun n ↦ max n 1` is computable in polynomial time on unary naturals. -/
lemma pt_max_unary_one :
    ComputableInPolyTime (fun n : ℕ ↦ max n 1) encUnary encUnary :=
  ComputableInPolyTime.unary_max.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))

/-- `estGrid` is computable in polynomial time on unary naturals. -/
lemma pt_estGrid : ComputableInPolyTime estGrid encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) pt_max_unary_one

private lemma pt_estAmpCopies : ComputableInPolyTime estAmpCopies encUnary encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8)
    ((ComputableInPolyTime.unary_pow 2).comp pt_estGrid)

private lemma pt_estTestTrials :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ estTestTrials p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let encP := encPair encUnary encUnary
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) encP encUnary :=
    ComputableInPolyTime.id'.fst'
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) encP encUnary :=
    ComputableInPolyTime.id'.snd'
  have hlog := computableInPolyTime_clog2.comp (pt_estGrid.comp h1)
  have hsum := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' h2 hlog) (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.unary_mul' hsum (ComputableInPolyTime.const 49)

/-- Strict PPT certificate for `classicalEstimateProg` from any strict PPT decider `dec`. -/
theorem isPPTOn_classicalEstimateProg
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    (hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec) :
    IsPPTOn encEstCircIn encUnary (classicalEstimateProg dec) := by
  let encQ := encPair encEstCircIn encUnary
  have hp : ComputableInPolyTime (fun q : EstCircIn × ℕ ↦ q.1) encQ encEstCircIn :=
    ComputableInPolyTime.id'.fst'
  have hidx : ComputableInPolyTime (fun q : EstCircIn × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'
  have hC : ComputableInPolyTime (fun q : EstCircIn × ℕ ↦ q.1.1.1) encQ encLayeredCircuit :=
    hp.fst'.fst'
  have hx : ComputableInPolyTime (fun q : EstCircIn × ℕ ↦ q.1.1.2) encQ encBits :=
    hp.fst'.snd'
  have hinv : ComputableInPolyTime (fun q : EstCircIn × ℕ ↦ q.1.2.1) encQ encUnary :=
    hp.snd'.fst'
  have hconf : ComputableInPolyTime (fun q : EstCircIn × ℕ ↦ q.1.2.2.1) encQ encUnary :=
    hp.snd'.snd'.fst'
  have hbud : ComputableInPolyTime (fun q : EstCircIn × ℕ ↦ q.1.2.2.2) encQ encUnary :=
    hp.snd'.snd'.snd'
  have hE := pt_estGrid.comp hinv
  have hk := pt_estAmpCopies.comp hinv
  have hR := pt_estTestTrials.comp (hinv.prod hconf)
  dsimp only [Function.comp_def] at hE hk hR
  have hℓ : ComputableInPolyTime
      (fun q : EstCircIn × ℕ ↦ (q.2 + 1) * (8 * estGrid q.1.2.1)) encQ encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) hE)
  have hamp := computableInPolyTime_qncAmplify.comp (hC.prod (hx.prod (hk.prod hℓ)))
  dsimp only [Function.comp_def] at hamp
  have harg : ComputableInPolyTime
      (fun q : EstCircIn × ℕ ↦
        ((qncAmplify q.1.1.1 q.1.1.2 (estAmpCopies q.1.2.1) ((q.2 + 1) * (8 * estGrid q.1.2.1)),
          ([] : List Bool)), q.1.2.2.2))
      encQ (encPair (encPair encLayeredCircuit encBits) encUnary) :=
    (hamp.prod (ComputableInPolyTime.const ([] : List Bool))).prod hbud
  have hcall : IsPPTOn encQ encBool (fun q : EstCircIn × ℕ ↦
      dec ((qncAmplify q.1.1.1 q.1.1.2 (estAmpCopies q.1.2.1)
        ((q.2 + 1) * (8 * estGrid q.1.2.1)), []), q.1.2.2.2)) :=
    hdec.preprocess harg
  have htest := (hcall.testProbabilityLT hR (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.const 2)).map ComputableInPolyTime.bool_not
  have hrange : ComputableInPolyTime (fun p : EstCircIn ↦ List.range (estGrid p.2.1))
      encEstCircIn (encList encUnary) :=
    (pt_estGrid.comp ComputableInPolyTime.id'.snd'.fst').trans ComputableInPolyTime.range
  have hmapM := IsPPTOn.mapMWith (input := encEstCircIn) (element := encUnary) (output := encBool)
    (program := fun p idx ↦
      Bool.not <$> OracleComp.testProbabilityLT (estTestTrials p.2.1 p.2.2.1) 1 2
        (dec ((qncAmplify p.1.1 p.1.2 (estAmpCopies p.2.1)
          ((idx + 1) * (8 * estGrid p.2.1)), []), p.2.2.2)))
    htest hrange
  have hcnt : ComputableInPolyTime (fun bs : List Bool ↦ bs.count true)
      (encList encBool) encUnary :=
    ComputableInPolyTime.countWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const true)
  exact (hmapM.map hcnt).congr fun p ↦ by
    unfold classicalEstimateProg
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]
    rfl

/-- Every output in the support of `classicalEstimateProg` is at most `estGrid invEps`. -/
lemma classicalEstimateProg_le_estGrid
    (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool) (p : EstCircIn) {cnt : ℕ}
    (hcnt : cnt ∈ (ProbComp.eval (classicalEstimateProg dec p)).support) :
    cnt ≤ estGrid p.2.1 := by
  unfold classicalEstimateProg at hcnt
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hcnt
  obtain ⟨bs, hbs, hpure⟩ := hcnt
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpure
  subst hpure
  have hlen := (ProbComp.mem_support_mapM_iff _ _ _).mp hbs |>.length_eq
  simp only [List.length_range] at hlen
  exact List.count_le_length.trans hlen.symm.le

/-- **Core accuracy and failure-probability guarantee for `classicalEstimateProg`**: whenever `dec`
correctly decides every amplified circuit `qncAmplify C x k ((idx + 1) * (8 * E))` with `(2/3, 1/3)`
error at `budget`, `classicalEstimateProg` returns `cnt` with
`|(cnt : ℝ) / estGrid invEps - C.acceptProb x| < 1 / invEps` except with probability
`≤ (1 / 2) ^ conf`. -/
theorem classicalEstimateProg_error_le
    {dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool}
    {C : LayeredCircuit} {x : List Bool} (hC : C.WellFormed x.length)
    {invEps conf budget : ℕ} (hinv : 1 ≤ invEps)
    (hdec_ok : ∀ idx < estGrid invEps,
      let A := qncAmplify C x (estAmpCopies invEps) ((idx + 1) * (8 * estGrid invEps))
      (2 / 3 ≤ A.acceptProb [] → 2 / 3 ≤ Pr[dec ((A, []), budget)]) ∧
      (A.acceptProb [] ≤ 1 / 3 → Pr[dec ((A, []), budget)] ≤ 1 / 3)) :
    ((ProbComp.eval (classicalEstimateProg dec ((C, x), (invEps, conf, budget)))).toOuterMeasure
      {cnt | (1 : ℝ) / invEps ≤ |(cnt : ℝ) / estGrid invEps - C.acceptProb x|}).toReal ≤
      (1 / 2 : ℝ) ^ conf := by
  set E := estGrid invEps
  set k := estAmpCopies invEps
  set R := estTestTrials invEps conf
  set p := C.acceptProb x
  have hE_eq : E = 2 * invEps := by simp [E, estGrid, max_eq_left hinv]
  have hE2 : 2 ≤ E := by omega
  have hER : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have hinvR : (0 : ℝ) < invEps := by exact_mod_cast (by omega : 0 < invEps)
  have hp0 : 0 ≤ p := LayeredCircuit.acceptProb_nonneg C x
  have hp1 : p ≤ 1 := LayeredCircuit.acceptProb_le_one C x
  let prog (idx : ℕ) : ProbComp Bool :=
    Bool.not <$> OracleComp.testProbabilityLT R 1 2
      (dec ((qncAmplify C x k ((idx + 1) * (8 * E)), []), budget))
  let good (idx : ℕ) (b : Bool) : Prop :=
    ((((idx + 1 : ℕ) : ℝ) + 1 / 2) / E ≤ p → b = true) ∧
    (p ≤ (((idx + 1 : ℕ) : ℝ) - 1 / 2) / E → b = false)
  have hstep : ∀ idx ∈ List.range E,
      ((ProbComp.eval (prog idx)).toOuterMeasure {b | ¬ good idx b}).toReal ≤
        (1 / 2 : ℝ) ^ (conf + Nat.clog 2 E) := by
    intro idx hidx
    have hidx' : idx < E := List.mem_range.mp hidx
    set A := qncAmplify C x k ((idx + 1) * (8 * E))
    have haccA : A.acceptProb [] = binomTail k ((idx + 1) * (8 * E)) p :=
      acceptProb_qncAmplify hC k ((idx + 1) * (8 * E))
    have htest := ProbComp.testProbabilityLT_error_pow_of_bounds
      (confidence := conf + Nat.clog 2 E + 1) (inverseTolerance := 7)
      (numerator := 1) (denominator := 2) (by norm_num) (by norm_num)
      (dec ((A, []), budget)) (lower := 5 / 14) (upper := 9 / 14) (by norm_num) (by norm_num)
    have hR_eq : (conf + Nat.clog 2 E + 1 + 1) * 7 ^ 2 = R := by
      dsimp only [R, estTestTrials]; ring
    rw [hR_eq] at htest
    dsimp only [prog]
    rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
    refine ((Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun below hbad ↦ ?_).trans
      htest).trans ?_
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, good] at hbad ⊢
      intro hok
      apply hbad
      constructor
      · intro hge
        have hbt : 2 / 3 ≤ A.acceptProb [] := by
          rw [haccA]; exact binomTail_ge_two_thirds hE2 hp0 hp1 hge
        have hdec_ge : 2 / 3 ≤ (ProbComp.eval (dec ((A, []), budget)) true).toReal :=
          (hdec_ok idx hidx').1 hbt
        cases below with
        | false => rfl
        | true =>
          simp only [ite_true] at hok
          linarith
      · intro hle
        have hbt : A.acceptProb [] ≤ 1 / 3 := by
          rw [haccA]; exact binomTail_le_one_third hE2 hp0 hp1 hle
        have hdec_le : (ProbComp.eval (dec ((A, []), budget)) true).toReal ≤ 1 / 3 :=
          (hdec_ok idx hidx').2 hbt
        cases below with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hok
          linarith
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
  -- Combine union bound over all `E` grid points with the deterministic counting bound.
  have hmap_bad := (toOuterMeasure_mapM_bad_le prog good (List.range E) (by positivity) hstep)
  rw [List.length_range] at hmap_bad
  have hunion : ((ProbComp.eval ((List.range E).mapM prog)).toOuterMeasure
      {bs | ¬ List.Forall₂ good (List.range E) bs}).toReal ≤ (1 / 2 : ℝ) ^ conf :=
    hmap_bad.trans (nat_mul_half_pow_clog_le E conf)
  have hdet : ∀ bs : List Bool, List.Forall₂ good (List.range E) bs →
      |(bs.count true : ℝ) / E - p| < 1 / invEps := by
    intro bs hfa
    have hlen : bs.length = E := by simpa using hfa.length_eq.symm
    have hget : ∀ idx (hidx : idx < E), good idx (bs[idx]'(by omega)) := fun idx hidx ↦ by
      have := List.forall₂_iff_get.mp hfa |>.2 idx (by simpa using hidx) (by omega)
      simpa using this
    have hcnt_eq : bs.count true =
        (Finset.univ.filter fun idx : Fin E ↦ bs[idx.val]'(by omega) = true).card := by
      rw [List.count_eq_countP]
      have : bs = List.ofFn fun idx : Fin E ↦ bs[idx.val]'(by omega) := by
        refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp
      conv_lhs => rw [this]
      rw [List.countP_ofFn, Finset.card_filter]
      simp
    set S_T := Finset.univ.filter fun idx : Fin E ↦ bs[idx.val]'(by omega) = true
    have hupper : (S_T.card : ℝ) ≤ (E : ℝ) * p + 1 / 2 := by
      by_cases hne : S_T.Nonempty
      · set M := S_T.max' hne
        have hM_mem := S_T.max'_mem hne
        have hM_true : bs[M.val]'(by omega) = true := (Finset.mem_filter.mp hM_mem).2
        have hM_lt : (((M.val + 1 : ℕ) : ℝ) - 1 / 2) / E < p := by
          by_contra hle; push Not at hle
          have := (hget M.val M.isLt).2 hle
          rw [hM_true] at this; cases this
        have hcard_le : S_T.card ≤ M.val + 1 := by
          have hsub : S_T ⊆ Finset.univ.filter fun idx : Fin E ↦ idx.val ≤ M.val :=
            fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S_T.le_max' idx hidx⟩
          have hM_lt_E : M.val < E := M.isLt
          have hfin : (Finset.univ.filter fun idx : Fin E ↦ idx.val ≤ M.val).card = M.val + 1 := by
            have hinj : (Finset.univ.filter fun idx : Fin E ↦ idx.val ≤ M.val).image Fin.val =
                Finset.range (M.val + 1) := by
              ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              constructor
              · rintro ⟨idx, hle, rfl⟩; omega
              · intro hk; exact ⟨⟨k, by omega⟩, by dsimp; omega, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
          exact (Finset.card_le_card hsub).trans_eq hfin
        have h1 : ((M.val + 1 : ℕ) : ℝ) - 1 / 2 < (E : ℝ) * p := by
          rwa [div_lt_iff₀ hER, mul_comm] at hM_lt
        have h2 : (S_T.card : ℝ) ≤ ((M.val + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        nlinarith
    have hlower : (E : ℝ) * p - 3 / 2 < (S_T.card : ℝ) := by
      by_cases hsmall : (E : ℝ) * p < 3 / 2
      · have : (0 : ℝ) ≤ (S_T.card : ℝ) := Nat.cast_nonneg _
        linarith
      · push Not at hsmall
        set K := Nat.floor ((E : ℝ) * p - 1 / 2)
        have hK_le : (K : ℝ) ≤ (E : ℝ) * p - 1 / 2 := Nat.floor_le (by linarith)
        have hK_gt : (E : ℝ) * p - 3 / 2 < (K : ℝ) := by
          have := Nat.lt_floor_add_one ((E : ℝ) * p - 1 / 2)
          linarith
        have hK_le_E : K ≤ E := by
          have : (K : ℝ) < (E : ℝ) := by nlinarith
          exact_mod_cast this.le
        have hsub : Finset.univ.filter (fun idx : Fin E ↦ idx.val < K) ⊆ S_T := by
          intro idx hidx
          have hlt : idx.val < K := (Finset.mem_filter.mp hidx).2
          have hge : (((idx.val + 1 : ℕ) : ℝ) + 1 / 2) / E ≤ p := by
            rw [div_le_iff₀ hER, mul_comm]
            have : ((idx.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlt
            linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hget idx.val idx.isLt).1 hge⟩
        have hfin : (Finset.univ.filter fun idx : Fin E ↦ idx.val < K).card = K := by
          have hinj : (Finset.univ.filter fun idx : Fin E ↦ idx.val < K).image Fin.val =
              Finset.range K := by
            ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨idx, hlt, rfl⟩; exact hlt
            · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
        have hcard_ge : (K : ℝ) ≤ (S_T.card : ℝ) := by
          exact_mod_cast hfin ▸ Finset.card_le_card hsub
        linarith
    rw [hcnt_eq, abs_lt]
    have hE_cast : (E : ℝ) = 2 * (invEps : ℝ) := by exact_mod_cast hE_eq
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hER]
      rw [hE_cast] at hlower ⊢
      field_simp [hinvR.ne']
      linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hER]
      rw [hE_cast] at hupper ⊢
      field_simp [hinvR.ne']
      linarith
  unfold classicalEstimateProg
  dsimp only
  rw [ProbComp.eval_bind]
  have hmap : (ProbComp.eval ((List.range E).mapM prog)).bind
      (fun bs ↦ ProbComp.eval (pure (bs.count true))) =
      (ProbComp.eval ((List.range E).mapM prog)).map (fun bs ↦ bs.count true) := by
    simp only [ProbComp.eval_pure]; rfl
  change ((ProbComp.eval ((List.range E).mapM prog)).bind
      (fun bs ↦ ProbComp.eval (pure (bs.count true))) |>.toOuterMeasure
      {cnt | (1 : ℝ) / invEps ≤ |(cnt : ℝ) / E - p|}).toReal ≤ _
  rw [hmap, PMF.toOuterMeasure_map_apply]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun bs hbs ↦ ?_).trans hunion
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbs ⊢
  intro hfa
  linarith [hdet bs hfa]

/-- **`claim:classical_estimation` (`oracle-implications.tex:26-35`)**: assuming
`PromiseBPP = PromiseBQP`, there is a strict PPT algorithm taking a layered quantum circuit `C`,
input `x`, inverse accuracy `invEps`, and confidence `conf` in unary, returning
`cnt ≤ estGrid invEps` such that `|(cnt : ℝ) / estGrid invEps - C.acceptProb x| < 1 / invEps`
with probability at least `1 - (1 / 2) ^ conf`. -/
theorem claim_classical_estimation (hEq : PromiseBPP = PromiseBQP) :
    ∃ est : (LayeredCircuit × List Bool) × (ℕ × ℕ) → ProbComp ℕ,
      IsPPTOn (encPair (encPair encLayeredCircuit encBits) (encPair encUnary encUnary))
        encUnary est ∧
      (∀ C x invEps conf cnt,
        cnt ∈ (ProbComp.eval (est ((C, x), (invEps, conf)))).support → cnt ≤ estGrid invEps) ∧
      ∀ C x invEps conf, C.WellFormed x.length → 1 ≤ invEps →
        ((ProbComp.eval (est ((C, x), (invEps, conf)))).toOuterMeasure
          {cnt | (1 : ℝ) / invEps ≤ |(cnt : ℝ) / estGrid invEps - C.acceptProb x|}).toReal ≤
          (1 / 2 : ℝ) ^ conf := by
  have hmem : CircuitAcceptPromise ∈ PromiseBPP := hEq.symm ▸ circuitAcceptPromise_mem_PromiseBQP
  obtain ⟨M, hM, hMyes, hMno⟩ := (mem_PromiseBPP_iff_exists_isPPTOn).mp hmem
  let dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool :=
    fun p ↦ M (encodeBQPCircuit p.1.1 p.1.2)
  have hdec : IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec :=
    hM.preprocess (computableInPolyTime_encodeBQPCircuit.comp ComputableInPolyTime.id'.fst')
  let est : (LayeredCircuit × List Bool) × (ℕ × ℕ) → ProbComp ℕ :=
    fun p ↦ classicalEstimateProg dec (p.1, (p.2.1, p.2.2, 0))
  have hest : IsPPTOn (encPair (encPair encLayeredCircuit encBits) (encPair encUnary encUnary))
      encUnary est :=
    (isPPTOn_classicalEstimateProg hdec).preprocess
      (ComputableInPolyTime.id'.fst'.prod
        (ComputableInPolyTime.id'.snd'.fst'.prod
          (ComputableInPolyTime.id'.snd'.snd'.prod (ComputableInPolyTime.const 0))))
  refine ⟨est, hest, fun C x invEps conf cnt hcnt ↦
    classicalEstimateProg_le_estGrid dec ((C, x), (invEps, conf, 0)) hcnt,
    fun C x invEps conf hC hinv ↦ classicalEstimateProg_error_le hC hinv fun idx _ ↦ ?_⟩
  set A := qncAmplify C x (estAmpCopies invEps) ((idx + 1) * (8 * estGrid invEps))
  have hAwf : A.WellFormed 0 := wellFormed_qncAmplify hC _ _
  constructor
  · intro hyes
    exact hMyes (encodeBQPCircuit A [])
      (mem_CircuitAcceptPromise_yes.mpr ⟨A, [], hAwf, rfl, hyes⟩)
  · intro hno
    have hnot := hMno (encodeBQPCircuit A [])
      (mem_CircuitAcceptPromise_no.mpr ⟨A, [], hAwf, rfl, hno⟩)
    rw [ProbComp.probability_not] at hnot
    linarith

/-- Depth preservation of `qncAmplify`: if `C.depth ≤ c₁ * (⌈log₂(C.width + 2)⌉) ^ c₂`, then for
`1 ≤ k` and `1 ≤ ℓ`, `qncAmplify C x k ℓ` has depth at most
`(c₁ + 40) * (⌈log₂((qncAmplify C x k ℓ).width + 2)⌉) ^ max c₂ 2`. -/
lemma depth_qncAmplify_polylog {c₁ c₂ : ℕ} {C : LayeredCircuit} {x : List Bool}
    (hC : C.WellFormed x.length) (hD : C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂)
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (qncAmplify C x k ℓ).depth ≤
      (c₁ + 40) * (Nat.clog 2 ((qncAmplify C x k ℓ).width + 2)) ^ max c₂ 2 := by
  by_cases hkl : k < ℓ
  · have hzero : (qncAmplify C x k ℓ).depth = 0 := by
      simp only [qncAmplify_eq]
      rw [ite_eq_right (by omega), ite_eq_left hkl, LayeredCircuit.depth_eq]
      rfl
    rw [hzero]; exact Nat.zero_le _
  · have hCw_pos : 0 < C.width := ((LayeredCircuit.wellFormed_iff _ _).mp hC).2.1
    have hW_eq : (qncAmplify C x k ℓ).width = ampWidth C.width k := by
      simp only [qncAmplify_eq]
      rw [ite_eq_right (by omega), ite_eq_right hkl]
    have hW_ge : 1 + k * C.width ≤ (qncAmplify C x k ℓ).width := by
      rw [hW_eq]
      simp only [ampWidth_eq, ampThreshCarryBase_eq, ampThreshSumBase_eq, ampConstBase_eq,
        ampCarryBase_eq, ampTreeBase_eq]
      omega
    have hCw_le : C.width ≤ (qncAmplify C x k ℓ).width := by
      have : 1 * C.width ≤ k * C.width := Nat.mul_le_mul_right _ hk
      omega
    have hk_le : k ≤ (qncAmplify C x k ℓ).width := by
      have : k * 1 ≤ k * C.width := Nat.mul_le_mul_left _ hCw_pos
      omega
    set L := Nat.clog 2 ((qncAmplify C x k ℓ).width + 2)
    have hL1 : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
    have hLc : Nat.clog 2 (C.width + 2) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hLk : Nat.clog 2 (k + 2) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hdep := depth_qncAmplify_le C x k ℓ
    have hp1 : (Nat.clog 2 (C.width + 2)) ^ c₂ ≤ L ^ max c₂ 2 :=
      (Nat.pow_le_pow_left hLc c₂).trans (Nat.pow_le_pow_right hL1 (le_max_left _ _))
    have hp2 : (Nat.clog 2 (k + 2)) ^ 2 ≤ L ^ max c₂ 2 :=
      (Nat.pow_le_pow_left hLk 2).trans (Nat.pow_le_pow_right hL1 (le_max_right _ _))
    have h1_le : 1 ≤ L ^ max c₂ 2 := Nat.one_le_pow _ _ hL1
    have hC_le : C.depth ≤ c₁ * L ^ max c₂ 2 := hD.trans (Nat.mul_le_mul_left c₁ hp1)
    nlinarith

/-- Extract a strict PPT circuit decider with unary quasipolynomial budget from
`PromiseQNC ⊆ PromiseQuasi` for any fixed depth parameters `(c₁, c₂)`. -/
theorem exists_qnc_decider_of_subset (hSub : PromiseQNC ⊆ PromiseQuasi) (c₁ c₂ : ℕ) :
    ∃ (cQ : ℕ) (dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool),
      IsPPTOn (encPair (encPair encLayeredCircuit encBits) encUnary) encBool dec ∧
      ∀ (C : LayeredCircuit) (x : List Bool) (budget : ℕ),
        C.WellFormed x.length →
        C.depth ≤ c₁ * (Nat.clog 2 (C.width + 2)) ^ c₂ →
        quasiBound cQ (encodeQNCCircuit c₁ c₂ C x).length ≤ budget →
        (2 / 3 ≤ C.acceptProb x → 2 / 3 ≤ Pr[dec ((C, x), budget)]) ∧
        (C.acceptProb x ≤ 1 / 3 → Pr[dec ((C, x), budget)] ≤ 1 / 3) := by
  have hmem : LayeredCircuitAcceptPromise c₁ c₂ ∈ PromiseQuasi :=
    hSub (layeredCircuitAcceptPromise_mem_PromiseQNC c₁ c₂)
  obtain ⟨cQ, M, hM, hMyes, hMno⟩ := mem_PromiseQuasi_iff.mp hmem
  let dec : (LayeredCircuit × List Bool) × ℕ → ProbComp Bool :=
    fun p ↦ M (padQuasiCapped p.2 cQ (encodeQNCCircuit c₁ c₂ p.1.1 p.1.2))
  have hprep : ComputableInPolyTime
      (fun p : (LayeredCircuit × List Bool) × ℕ ↦
        padQuasiCapped p.2 cQ (encodeQNCCircuit c₁ c₂ p.1.1 p.1.2))
      (encPair (encPair encLayeredCircuit encBits) encUnary) encBits :=
    (computableInPolyTime_padQuasiCapped cQ).comp
      ((computableInPolyTime_encodeQNCCircuit c₁ c₂).comp ComputableInPolyTime.id'.fst'
        |>.prod ComputableInPolyTime.id'.snd')
  refine ⟨cQ, dec, hM.preprocess hprep, fun C x budget hC hD hbud ↦ ?_⟩
  have hpad : padQuasiCapped budget cQ (encodeQNCCircuit c₁ c₂ C x) =
      padQuasi cQ (encodeQNCCircuit c₁ c₂ C x) := padQuasiCapped_eq_padQuasi hbud
  constructor
  · intro hyes
    dsimp only [dec]; rw [hpad]
    exact hMyes (encodeQNCCircuit c₁ c₂ C x)
      (mem_LayeredCircuitAcceptPromise_yes.mpr ⟨C, x, hC, hD, rfl, hyes⟩)
  · intro hno
    dsimp only [dec]; rw [hpad]
    exact hMno (encodeQNCCircuit c₁ c₂ C x)
      (mem_LayeredCircuitAcceptPromise_no.mpr ⟨C, x, hC, hD, rfl, hno⟩)


end Papers.arxiv_2608_19158

end
