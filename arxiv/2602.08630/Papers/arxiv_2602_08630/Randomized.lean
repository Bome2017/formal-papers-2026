module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah Brown-Cohen, Geoffrey Irving, Simon
   C. Marshall, Ilan Newman, Georgios Piliouras, Mario Szegedy, "Debate is efficient with your
   time", arXiv:2602.08630, https://arxiv.org/abs/2602.08630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08630.CircuitBounds
import Cslib.Computability.Circuit.Boolean.Basic
import Cslib.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Probability.Minimax
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Verifiers: Lower Bound and Derandomization

Formalization of Section 5 of arXiv:2602.08630 (*Debate is efficient with your time*,
`main.tex:630-764`):

* **Theorem `thm:lb_randomised`** (`card_le_three_mul_two_pow_sub_one_of_randomizedVerifier`,
  `logb_sub_three_le_depth_of_randomizedVerifier`): if `f` depends on all `n` input variables and
  `T` is a randomized verifier with error `≤ 1 / 3` for a valid debate system `D` for `f`, then
  `n ≤ 3 * (2 ^ T.depth - 1)` and hence `Real.logb 2 n - 3 ≤ T.depth` (for `0 < n`).
* **Linear-size De Morgan threshold and decision-tree synthesis**: explicit carry-save / column
  popcount (`≤ 9 * (m - 1)` gates), constant threshold comparator (`≤ Nat.log 2 m + 1` gates), and
  shared-constant decision-tree synthesis (`≤ 5 * 2 ^ (q - 1) - 4` gates for `1 ≤ q`).
* **Randomized-to-deterministic DQC bound** (`dqc_lt_add_logb_add_ten_of_randomizedVerifier`,
  `main.tex:746-751`): if `T` is a randomized verifier with error `≤ 1 / 3` for a valid
  `k`-round debate `D` for `f` (`0 < 2 * k + n`), then
  `dqc f < T.depth + Real.logb 2 (2 * k + n) + 10`.
* **Non-vacuity witnesses** on non-degenerate `n = 2` parity functions confirming joint
  satisfiability of all main theorem hypotheses.
-/

public section

namespace Papers.arxiv_2602_08630

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Convexity Finset

/-! ### Section 5.1: Randomized Lower Bound (`thm:lb_randomised`) -/

/-- Natural-number form of **Theorem `thm:lb_randomised`** (`main.tex:651-740`): if `f` depends
on all `n` of its variables and `T` is a randomized verifier with error at most `1 / 3` for a
valid `k`-round debate `D` for `f`, then `n ≤ 3 * (2 ^ T.depth - 1)`. -/
theorem card_le_three_mul_two_pow_sub_one_of_randomizedVerifier {n k : ℕ} {f : BooleanFunction n}
    (hf : DependsOnAll f) (D : ValidDebateSystem f k)
    (T : RandomizedDecisionTree (Fin (n + 2 * k)) Bool)
    (hT : IsRandomizedVerifier D T (1 / 3)) :
    n ≤ 3 * (2 ^ T.depth - 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  -- For each coordinate `i`, choose a flip pair `(w0 i, w1 i)` differing only at `i` with
  -- `f (w0 i) = false` and `f (w1 i) = true`, and form their interleaved transcript `tr i`.
  choose w0 w1 hdiff h0 h1 using fun i : Fin n =>
    exists_flip_pair_of_dependsOnCoord (dependsOnAll_iff.mp hf i)
  let tr : Fin n → Transcript k := fun i => play (D.prover0 (w0 i)) (D.prover1 (w1 i))
  let z : Fin n × Bool → BitString (n + 2 * k) := fun p =>
    combineInput (if p.2 then w1 p.1 else w0 p.1) (tr p.1)
  have herr_z : ∀ p : Fin n × Bool,
      RandomizedDecisionTree.errorProb T D.verifierEval (z p) ≤ 1 / 3 := by
    intro ⟨i, b⟩
    have hvalid := D.isValidTranscriptOn_interleaved (h0 i) (h1 i)
    cases b
    · exact isRandomizedVerifier_iff.mp hT (w0 i) (tr i) hvalid.1
    · exact isRandomizedVerifier_iff.mp hT (w1 i) (tr i) hvalid.2
  -- Average error of each deterministic tree `t` over the uniform distribution on `Fin n × Bool`.
  let g : DecisionTree (Fin (n + 2 * k)) Bool → ℝ := fun t =>
    (∑ p : Fin n × Bool, if t.eval (z p) = D.verifierEval (z p) then (0 : ℝ) else 1) /
      (2 * (n : ℝ))
  have havg : (T.weights.sum fun t w => w * g t) ≤ 1 / 3 := by
    have hswap : (T.weights.sum fun t w => w * g t) =
        (∑ p : Fin n × Bool, RandomizedDecisionTree.errorProb T D.verifierEval (z p)) /
          (2 * (n : ℝ)) := by
      simp only [g, RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum, mul_div_assoc',
        ← Finset.sum_div, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    rw [hswap, div_le_iff₀ (by positivity)]
    calc ∑ p : Fin n × Bool, RandomizedDecisionTree.errorProb T D.verifierEval (z p)
        ≤ ∑ _p : Fin n × Bool, (1 / 3 : ℝ) := Finset.sum_le_sum fun p _ => herr_z p
      _ = (Fintype.card (Fin n × Bool) : ℝ) * (1 / 3 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 1 / 3 * (2 * (n : ℝ)) := by
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
            Nat.cast_ofNat]
          ring
  obtain ⟨t, ht_supp, hgt⟩ := StdSimplex.exists_mem_support_le_sum_mul T g
  have hgt_le : g t ≤ 1 / 3 := hgt.trans havg
  -- Every coordinate `i` whose input wire is unqueried by `t` causes `t` to err on at least one
  -- of `(i, false)` or `(i, true)`.
  let unqueried : Finset (Fin n) := Finset.univ.filter fun i => inputWire i ∉ t.allQueries
  have hpair_err : ∀ i ∈ unqueried,
      (1 : ℝ) ≤ (if t.eval (z (i, false)) = D.verifierEval (z (i, false)) then 0 else 1) +
        (if t.eval (z (i, true)) = D.verifierEval (z (i, true)) then 0 else 1) := by
    intro i hi
    have hnot : inputWire i ∉ t.allQueries := (Finset.mem_filter.mp hi).2
    have hagree : ∀ q ∈ t.queries (z (i, false)), z (i, true) q = z (i, false) q := by
      intro q hq
      have hq_all : q ∈ t.allQueries := t.queries_subset_allQueries _ hq
      have hq_ne : q ≠ inputWire i := fun heq => hnot (heq ▸ hq_all)
      revert hq_ne
      refine Fin.addCases (fun a hq_ne => ?_) (fun a _ => ?_) q
      · have ha : a ≠ i := fun heq => hq_ne (by subst heq; exact Fin.ext (inputWire_val a).symm)
        simp only [z, Bool.false_eq_true, ↓reduceIte, combineInput_castAdd]
        exact (hdiff i a ha).symm
      · simp only [z, combineInput_natAdd]
    have hteq : t.eval (z (i, true)) = t.eval (z (i, false)) :=
      t.eval_eq_of_forall_mem_queries hagree
    have hD0 : D.verifierEval (z (i, false)) = false := by
      rw [ValidDebateSystem.verifierEval_eq]
      exact D.prover0_wins (w0 i) (h0 i) (D.prover1 (w1 i))
    have hD1 : D.verifierEval (z (i, true)) = true := by
      rw [ValidDebateSystem.verifierEval_eq]
      exact D.prover1_wins (w1 i) (h1 i) (D.prover0 (w0 i))
    rw [hteq, hD0, hD1]
    cases t.eval (z (i, false)) <;> simp
  have hsum_ge : (unqueried.card : ℝ) ≤
      ∑ p : Fin n × Bool, if t.eval (z p) = D.verifierEval (z p) then (0 : ℝ) else 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, add_comm]
    calc (unqueried.card : ℝ) = ∑ _i ∈ unqueried, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ unqueried,
            ((if t.eval (z (i, false)) = D.verifierEval (z (i, false)) then (0 : ℝ) else 1) +
             (if t.eval (z (i, true)) = D.verifierEval (z (i, true)) then (0 : ℝ) else 1)) :=
          Finset.sum_le_sum hpair_err
      _ ≤ ∑ i : Fin n,
            ((if t.eval (z (i, false)) = D.verifierEval (z (i, false)) then (0 : ℝ) else 1) +
             (if t.eval (z (i, true)) = D.verifierEval (z (i, true)) then (0 : ℝ) else 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
            positivity
  have hcard_queried : (Finset.univ.filter fun i : Fin n => inputWire i ∈ t.allQueries).card ≤
      t.allQueries.card := by
    calc (Finset.univ.filter fun i : Fin n => inputWire i ∈ t.allQueries).card
        = ((Finset.univ.filter fun i : Fin n => inputWire i ∈ t.allQueries).image
            (@inputWire n k)).card :=
          (Finset.card_image_of_injective _ inputWire_injective).symm
      _ ≤ t.allQueries.card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun i hi => (Finset.mem_filter.mp hi).2)
  have hsplit_n : (Finset.univ.filter fun i : Fin n => inputWire i ∈ t.allQueries).card +
      unqueried.card = n := by
    simpa [unqueried] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i => inputWire i ∈ t.allQueries)
  have hunq_le : (unqueried.card : ℝ) ≤ (2 * (n : ℝ)) / 3 := by
    have hmul : (∑ p : Fin n × Bool,
        if t.eval (z p) = D.verifierEval (z p) then (0 : ℝ) else 1) ≤ (2 * (n : ℝ)) / 3 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hgt_le
      linarith
    exact hsum_ge.trans hmul
  have hn_le_3q : n ≤ 3 * t.allQueries.card := by
    have hreal : (n : ℝ) ≤ 3 * (t.allQueries.card : ℝ) := by
      have h1 : (n : ℝ) ≤ (t.allQueries.card : ℝ) + (unqueried.card : ℝ) := by
        have : n ≤ t.allQueries.card + unqueried.card := by omega
        exact_mod_cast this
      linarith
    exact_mod_cast hreal
  have ht_q : t.allQueries.card ≤ 2 ^ t.depth - 1 := card_allQueries_le_two_pow_sub_one t
  have ht_d : 2 ^ t.depth ≤ 2 ^ T.depth :=
    Nat.pow_le_pow_right Nat.two_pos (RandomizedDecisionTree.depth_le_depth ht_supp)
  omega

/-- **Theorem `thm:lb_randomised`** (`main.tex:651-656`): if `f` depends on all `n` variables
(`0 < n`) and `T` is a randomized verifier with error at most `1 / 3` for a valid debate `D` for
`f`, then `T.depth ≥ log₂ n - 3`. -/
theorem logb_sub_three_le_depth_of_randomizedVerifier {n k : ℕ} {f : BooleanFunction n}
    (hn : 0 < n) (hf : DependsOnAll f) (D : ValidDebateSystem f k)
    (T : RandomizedDecisionTree (Fin (n + 2 * k)) Bool)
    (hT : IsRandomizedVerifier D T (1 / 3)) :
    Real.logb 2 (n : ℝ) - 3 ≤ (T.depth : ℝ) := by
  have hnat := card_le_three_mul_two_pow_sub_one_of_randomizedVerifier hf D T hT
  have hlt : n < 2 ^ (T.depth + 3) := by
    have : 2 ^ (T.depth + 3) = 8 * 2 ^ T.depth := by rw [pow_add]; ring
    have hpos : 0 < 2 ^ T.depth := Nat.two_pow_pos _
    omega
  have hreal : (n : ℝ) < (2 : ℝ) ^ (T.depth + 3) := by exact_mod_cast hlt
  have hlog : Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ (T.depth + 3)) :=
    Real.logb_lt_logb one_lt_two (by exact_mod_cast hn) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add,
    Nat.cast_ofNat] at hlog
  linarith

/-! ### Section 5.2: Linear-Size De Morgan Popcount, Threshold, and Decision-Tree Synthesis -/

/-- Half adder over the De Morgan basis: computes both `a ^^ b` and `a && b` in `4` gates by
reusing the conjunction `a && b` inside `a ^^ b = (a || b) && !(a && b)`. -/
private theorem synth_halfAdder {m : ℕ} (a b : BooleanFunction m) :
    Synthesis interpretation {a, b}
      {fun x => a x ^^ b x, fun x => a x && b x} 4 := by
  have h_and : Synthesis interpretation {a, b} {fun x => a x && b x} 1 :=
    (Synthesis.of_mem (by simp)).and (Synthesis.of_mem (by simp))
  have h_xor : Synthesis interpretation ({a, b} ∪ {fun x => a x && b x})
      {fun x => a x ^^ b x} 3 := by
    have h_or : Synthesis interpretation ({a, b} ∪ {fun x => a x && b x})
        {fun x => a x || b x} 1 :=
      (Synthesis.of_mem (by simp)).or (Synthesis.of_mem (by simp))
    have h_not : Synthesis interpretation ({a, b} ∪ {fun x => a x && b x})
        {fun x => !(a x && b x)} 1 :=
      (Synthesis.of_mem (by simp)).not
    refine Synthesis.congr_iff (h_or.and h_not) fun x => ?_
    cases a x <;> cases b x <;> rfl
  refine (h_and.comp h_xor).mono Set.Subset.rfl ?_ (by omega)
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hf ⊢
  tauto

/-- Full adder over the De Morgan basis: computes both the 1-bit sum `(a ^^ b) ^^ c` and the
carry `(a && b) || ((a ^^ b) && c)` in `9` gates. -/
private theorem synth_fullAdder {m : ℕ} (a b c : BooleanFunction m) :
    Synthesis interpretation {a, b, c}
      {fun x => (a x ^^ b x) ^^ c x,
       fun x => (a x && b x) || ((a x ^^ b x) && c x)} 9 := by
  let s1 : BooleanFunction m := fun x => a x ^^ b x
  let ab : BooleanFunction m := fun x => a x && b x
  let sum : BooleanFunction m := fun x => s1 x ^^ c x
  let sc : BooleanFunction m := fun x => s1 x && c x
  let carry : BooleanFunction m := fun x => ab x || sc x
  have h1 : Synthesis interpretation {a, b, c} {s1, ab} 4 :=
    (synth_halfAdder a b).mono (by intro f hf; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hf ⊢; tauto) Set.Subset.rfl le_rfl
  have h2 : Synthesis interpretation ({a, b, c} ∪ {s1, ab}) {sum, sc} 4 :=
    (synth_halfAdder s1 c).mono (by intro f hf; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_union] at hf ⊢; tauto) Set.Subset.rfl le_rfl
  have h3 : Synthesis interpretation ({a, b, c} ∪ ({s1, ab} ∪ {sum, sc})) {carry} 1 :=
    (Synthesis.of_mem (by simp)).or (Synthesis.of_mem (by simp))
  have h12 : Synthesis interpretation {a, b, c} ({s1, ab} ∪ {sum, sc}) 8 := h1.comp h2
  refine (h12.comp h3).mono Set.Subset.rfl ?_ (by omega)
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at hf ⊢
  tauto

/-- Reduce a column of wires to one parity bit and `⌊wires.length / 2⌋` carry wires using half
and full adders. -/
private def reduceColumn {m : ℕ} :
    List (BooleanFunction m) → BooleanFunction m × List (BooleanFunction m)
  | [] => (fun _ => false, [])
  | [a] => (a, [])
  | [a, b] => (fun x => a x ^^ b x, [fun x => a x && b x])
  | a :: b :: c :: rest =>
      ((reduceColumn ((fun x => (a x ^^ b x) ^^ c x) :: rest)).1,
       (fun x => (a x && b x) || ((a x ^^ b x) && c x)) ::
         (reduceColumn ((fun x => (a x ^^ b x) ^^ c x) :: rest)).2)
termination_by l => l.length

private theorem length_reduceColumn_snd {m : ℕ} (l : List (BooleanFunction m)) :
    (reduceColumn l).2.length = l.length / 2 := by
  induction l using reduceColumn.induct with
  | case1 => simp [reduceColumn]
  | case2 a => simp [reduceColumn]
  | case3 a b => simp [reduceColumn]
  | case4 a b c rest ih =>
      simp only [reduceColumn, List.length_cons] at ih ⊢
      omega

private theorem count_reduceColumn {m : ℕ} (l : List (BooleanFunction m)) (x : BitString m) :
    ((reduceColumn l).1 x).toNat + 2 * ((reduceColumn l).2.map (· x)).count true =
      (l.map (· x)).count true := by
  induction l using reduceColumn.induct with
  | case1 => simp [reduceColumn]
  | case2 a =>
      simp only [reduceColumn, List.map_nil, List.count_nil, Nat.mul_zero, Nat.add_zero,
        List.map_cons, List.count_cons]
      cases a x <;> simp
  | case3 a b =>
      simp only [reduceColumn, List.map_cons, List.map_nil, List.count_cons, List.count_nil]
      cases a x <;> cases b x <;> decide
  | case4 a b c rest ih =>
      simp only [reduceColumn, List.map_cons, List.count_cons] at ih ⊢
      have hfa : (a x).toNat + (b x).toNat + (c x).toNat =
          ((a x ^^ b x) ^^ c x).toNat + 2 * ((a x && b x) || ((a x ^^ b x) && c x)).toNat := by
        cases a x <;> cases b x <;> cases c x <;> decide
      have hcount_bit : ∀ u : Bool, (if u == true then 1 else 0) = u.toNat := by
        intro u; cases u <;> rfl
      simp only [hcount_bit] at ih ⊢
      omega

private theorem synth_reduceColumn {m : ℕ} {s : Set (BooleanFunction m)}
    (hfalse : (fun _ => false) ∈ s) (l : List (BooleanFunction m)) (hl : ∀ f ∈ l, f ∈ s) :
    Synthesis interpretation s
      ({(reduceColumn l).1} ∪ {f | f ∈ (reduceColumn l).2}) (9 * (l.length / 2)) := by
  induction l using reduceColumn.induct generalizing s with
  | case1 =>
      simp only [reduceColumn, List.not_mem_nil, Set.ofPred_false, Set.union_empty, List.length_nil]
      exact Synthesis.of_mem hfalse
  | case2 a =>
      simp only [reduceColumn, List.not_mem_nil, Set.ofPred_false, Set.union_empty,
        List.length_singleton]
      exact Synthesis.of_mem (hl a (by simp))
  | case3 a b =>
      simp only [reduceColumn, List.length_cons, List.length_nil]
      refine (synth_halfAdder a b).mono ?_ ?_ (by omega)
      · intro f hf
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
        rcases hf with rfl | rfl
        · exact hl f (by simp)
        · exact hl f (by simp)
      · intro f hf
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          List.mem_singleton, Set.mem_insert_iff] at hf ⊢
        exact hf
  | case4 a b c rest ih =>
      let s1 : BooleanFunction m := fun x => (a x ^^ b x) ^^ c x
      let cy : BooleanFunction m := fun x => (a x && b x) || ((a x ^^ b x) && c x)
      have hfa : Synthesis interpretation s {s1, cy} 9 :=
        (synth_fullAdder a b c).mono (by
          intro f hf
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
          rcases hf with rfl | rfl | rfl
          · exact hl f (by simp)
          · exact hl f (by simp)
          · exact hl f (by simp)) Set.Subset.rfl le_rfl
      have hrest := ih (s := s ∪ {s1, cy}) (Set.mem_union_left _ hfalse) (by
        intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hmem
        · exact Set.mem_union_right _ (by simp [s1])
        · exact Set.mem_union_left _ (hl f (by simp [hmem])))
      refine (hfa.comp hrest).mono Set.Subset.rfl ?_ ?_
      · intro f hf
        simp only [reduceColumn, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          List.mem_cons, Set.mem_insert_iff] at hf ⊢
        tauto
      · simp only [List.length_cons]
        omega

/-- Binary representation (LSB first) of the Hamming weight of `l` across `w` bit positions. -/
private def popcountBits {m : ℕ} :
    ℕ → List (BooleanFunction m) → List (BooleanFunction m)
  | 0, _ => []
  | w + 1, l =>
      let res := reduceColumn l
      res.1 :: popcountBits w res.2

/-- Integer value of an LSB-first list of Boolean functions at input `x`. -/
private def bitsVal {m : ℕ} : List (BooleanFunction m) → BitString m → ℕ
  | [], _ => 0
  | b :: bs, x => (b x).toNat + 2 * bitsVal bs x

private theorem length_popcountBits {m : ℕ} :
    ∀ (w : ℕ) (l : List (BooleanFunction m)), (popcountBits w l).length = w
  | 0, _ => rfl
  | w + 1, l => by simp [popcountBits, length_popcountBits]

private theorem bitsVal_popcountBits {m : ℕ} :
    ∀ (w : ℕ) (l : List (BooleanFunction m)) (_hl : l.length < 2 ^ w) (x : BitString m),
      bitsVal (popcountBits w l) x = (l.map (· x)).count true
  | 0, l, hl, x => by
      have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst hnil
      rfl
  | w + 1, l, hl, x => by
      simp only [popcountBits, bitsVal]
      have hlen : (reduceColumn l).2.length < 2 ^ w := by
        rw [length_reduceColumn_snd]
        rw [pow_succ, mul_comm] at hl
        omega
      rw [bitsVal_popcountBits w (reduceColumn l).2 hlen x]
      exact count_reduceColumn l x

private theorem synth_popcountBits {m : ℕ} :
    ∀ (w : ℕ) {s : Set (BooleanFunction m)} (_hfalse : (fun _ => false) ∈ s)
      (l : List (BooleanFunction m)) (_hl : ∀ f ∈ l, f ∈ s),
      Synthesis interpretation s {f | f ∈ popcountBits w l} (9 * (l.length - 1))
  | 0, s, _, l, _ => by
      simp only [popcountBits, List.not_mem_nil, Set.ofPred_false]
      exact (Synthesis.of_subset (Set.empty_subset s)).mono Set.Subset.rfl Set.Subset.rfl
        (Nat.zero_le _)
  | w + 1, s, hfalse, l, hl => by
      have hcol := synth_reduceColumn hfalse l hl
      have hrec := synth_popcountBits w (s := s ∪ ({(reduceColumn l).1} ∪
        {f | f ∈ (reduceColumn l).2})) (Set.mem_union_left _ hfalse) (reduceColumn l).2
        (fun f hf => Set.mem_union_right _ (Set.mem_union_right _ hf))
      refine (hcol.comp hrec).mono Set.Subset.rfl ?_ ?_
      · intro f hf
        simp only [popcountBits, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union,
          Set.mem_singleton_iff] at hf ⊢
        tauto
      · rw [length_reduceColumn_snd]
        omega

/-- Constant threshold comparator (`bitsVal bs x ≥ t` when started from `acc = const true`) using
at most `bs.length` gates (one `OR` or `AND` per bit). -/
private def geConstBits {m : ℕ} :
    ℕ → List (BooleanFunction m) → BooleanFunction m → BooleanFunction m
  | _, [], acc => acc
  | t, b :: bs, acc =>
      let acc' : BooleanFunction m :=
        if t % 2 = 0 then (fun x => b x || acc x) else (fun x => b x && acc x)
      geConstBits (t / 2) bs acc'

private theorem geConstBits_eq_true_iff {m : ℕ} :
    ∀ (bs : List (BooleanFunction m)) (t : ℕ) (_ht : t < 2 ^ bs.length)
      (acc : BooleanFunction m) (x : BitString m),
      geConstBits t bs acc x = true ↔ 2 * t + 1 ≤ 2 * bitsVal bs x + (acc x).toNat
  | [], t, ht, acc, x => by
      have ht0 : t = 0 := by simpa using ht
      subst ht0
      simp only [geConstBits, bitsVal]
      cases acc x <;> decide
  | b :: bs, t, ht, acc, x => by
      simp only [List.length_cons, pow_succ, mul_comm _ 2] at ht
      have ht' : t / 2 < 2 ^ bs.length := by omega
      simp only [geConstBits, bitsVal]
      rw [geConstBits_eq_true_iff bs (t / 2) ht' _ x]
      by_cases hev : t % 2 = 0
      · simp only [hev, ↓reduceIte]
        cases b x <;> cases acc x <;> simp <;> omega
      · simp only [hev, ↓reduceIte]
        cases b x <;> cases acc x <;> simp <;> omega

private theorem synth_geConstBits {m : ℕ} :
    ∀ (bs : List (BooleanFunction m)) (t : ℕ) {s : Set (BooleanFunction m)}
      (_hbs : ∀ f ∈ bs, f ∈ s) (acc : BooleanFunction m) (_hacc : acc ∈ s),
      Synthesis interpretation s {geConstBits t bs acc} bs.length
  | [], _, _, _, acc, hacc => Synthesis.of_mem hacc
  | b :: bs, t, s, hbs, acc, hacc => by
      let acc' : BooleanFunction m :=
        if t % 2 = 0 then (fun x => b x || acc x) else (fun x => b x && acc x)
      have hstep : Synthesis interpretation s {acc'} 1 := by
        dsimp only [acc']
        split_ifs
        · exact (Synthesis.of_mem (hbs b (by simp))).or (Synthesis.of_mem hacc)
        · exact (Synthesis.of_mem (hbs b (by simp))).and (Synthesis.of_mem hacc)
      have hrec := synth_geConstBits bs (t / 2) (s := s ∪ {acc'})
        (fun f hf => Set.mem_union_left _ (hbs f (by simp [hf]))) acc'
        (Set.mem_union_right _ rfl)
      simpa [geConstBits, List.length_cons, Nat.add_comm] using hstep.trans hrec

/-- Linear-size De Morgan threshold synthesis: given `const false, const true` and wires `l`
available in `s`, testing whether at least `t` of the wires in `l` are `true` (for
`t < 2 ^ (Nat.log 2 l.length + 1)`) costs at most `9 * (l.length - 1) + (Nat.log 2 l.length + 1)`
gates. -/
private theorem synth_threshold_linear {m : ℕ} {s : Set (BooleanFunction m)}
    (hfalse : (fun _ => false) ∈ s) (htrue : (fun _ => true) ∈ s)
    (l : List (BooleanFunction m)) (hl : ∀ f ∈ l, f ∈ s)
    {t : ℕ} (ht : t < 2 ^ (Nat.log 2 l.length + 1)) :
    Synthesis interpretation s
      {fun x => decide (t ≤ (l.map (· x)).count true)}
      (9 * (l.length - 1) + (Nat.log 2 l.length + 1)) := by
  let w := Nat.log 2 l.length + 1
  have hlt : l.length < 2 ^ w := Nat.lt_pow_succ_log_self Nat.one_lt_two l.length
  let bs := popcountBits w l
  have hpop : Synthesis interpretation s {f | f ∈ bs} (9 * (l.length - 1)) :=
    synth_popcountBits w hfalse l hl
  have hcmp : Synthesis interpretation (s ∪ {f | f ∈ bs})
      {geConstBits t bs (fun _ => true)} w := by
    have hlen : bs.length = w := length_popcountBits w l
    rw [← hlen]
    exact synth_geConstBits bs t (fun f hf => Set.mem_union_right _ hf) (fun _ => true)
      (Set.mem_union_left _ htrue)
  refine Synthesis.congr_iff (hpop.trans hcmp) fun x => ?_
  have hlen : bs.length = w := length_popcountBits w l
  rw [geConstBits_eq_true_iff bs t (by rwa [hlen]) (fun _ => true) x,
    bitsVal_popcountBits w l hlt x]
  simp only [Bool.toNat_true, decide_eq_true_iff]
  omega

/-- Synthesizing a decision tree `t` of depth `≤ q` (`1 ≤ q`) from `inputs m` together with the
two shared constants `const false` and `const true` costs at most `5 * 2 ^ (q - 1) - 4` gates. -/
private theorem synth_decisionTree {m : ℕ} {s : Set (BooleanFunction m)}
    (hin : inputs m ⊆ s) (hfalse : (fun _ => false) ∈ s) (htrue : (fun _ => true) ∈ s) :
    ∀ (q : ℕ) (_hq : 1 ≤ q) (t : DecisionTree (Fin m) Bool) (_hd : t.depth ≤ q),
      Synthesis interpretation s {t.eval} (5 * 2 ^ (q - 1) - 4)
  | 0, hq, _, _ => by omega
  | 1, _, .leaf b, _ => by
      cases b
      · exact (Synthesis.of_mem hfalse).mono Set.Subset.rfl Set.Subset.rfl (by omega)
      · exact (Synthesis.of_mem htrue).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  | 1, _, .node i t0 t1, hd => by
      simp only [DecisionTree.depth_node] at hd
      have h0 : t0.depth = 0 := by omega
      have h1 : t1.depth = 0 := by omega
      cases t0 with
      | node _ _ _ => simp at h0
      | leaf b0 =>
        cases t1 with
        | node _ _ _ => simp at h1
        | leaf b1 =>
          have hxi : (fun x : BitString m => x i) ∈ s := hin ⟨i, rfl⟩
          cases b0 <;> cases b1
          · refine Synthesis.congr_iff
              ((Synthesis.of_mem hfalse).mono Set.Subset.rfl Set.Subset.rfl (by omega)) fun x => ?_
            simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
            cases x i <;> rfl
          · refine Synthesis.congr_iff
              ((Synthesis.of_mem hxi).mono Set.Subset.rfl Set.Subset.rfl (by omega)) fun x => ?_
            simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
            cases x i <;> rfl
          · refine Synthesis.congr_iff
              ((Synthesis.of_mem hxi).not.mono Set.Subset.rfl Set.Subset.rfl (by omega)) fun x => ?_
            simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
            cases x i <;> rfl
          · refine Synthesis.congr_iff
              ((Synthesis.of_mem htrue).mono Set.Subset.rfl Set.Subset.rfl (by omega)) fun x => ?_
            simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
            cases x i <;> simp
  | q + 2, _, .leaf b, _ => by
      cases b
      · exact (Synthesis.of_mem hfalse).mono Set.Subset.rfl Set.Subset.rfl (by omega)
      · exact (Synthesis.of_mem htrue).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  | q + 2, _, .node i t0 t1, hd => by
      simp only [DecisionTree.depth_node] at hd
      have ht0 := synth_decisionTree hin hfalse htrue (q + 1) (by omega) t0 (by omega)
      have ht1 := synth_decisionTree hin hfalse htrue (q + 1) (by omega) t1 (by omega)
      have hxi : (fun x : BitString m => x i) ∈ s := hin ⟨i, rfl⟩
      have hmux : Synthesis interpretation (s ∪ ({t0.eval} ∪ {t1.eval}))
          {fun x => (!x i && t0.eval x) || (x i && t1.eval x)} 4 := by
        have hnot : Synthesis interpretation (s ∪ ({t0.eval} ∪ {t1.eval}))
            {fun x => !x i} 1 :=
          (Synthesis.of_mem (Set.mem_union_left _ hxi)).not
        have hleft : Synthesis interpretation (s ∪ ({t0.eval} ∪ {t1.eval}))
            {fun x => !x i && t0.eval x} 2 :=
          hnot.and (Synthesis.of_mem (Set.mem_union_right _ (Set.mem_union_left _ rfl)))
        have hright : Synthesis interpretation (s ∪ ({t0.eval} ∪ {t1.eval}))
            {fun x => x i && t1.eval x} 1 :=
          (Synthesis.of_mem (Set.mem_union_left _ hxi)).and
            (Synthesis.of_mem (Set.mem_union_right _ (Set.mem_union_right _ rfl)))
        exact hleft.or hright
      have hcomb := (ht0.union ht1).trans hmux
      have heq : (fun x => (!x i && t0.eval x) || (x i && t1.eval x)) =
          (DecisionTree.node i t0 t1).eval := by
        funext x
        simp only [DecisionTree.eval_node]
        cases x i <;> simp
      rw [heq] at hcomb
      refine hcomb.mono Set.Subset.rfl Set.Subset.rfl ?_
      have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ, mul_comm]
      have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      rw [show q + 2 - 1 = q + 1 by omega, show q + 1 - 1 = q by omega, hpow]
      omega

/-! ### Section 5.3: Weighted Newman/Adleman Sampling and Derandomization Bound -/

/-- Weighted majority-vote derandomization on a finitely supported probability distribution
`μ : StdSimplex ℝ α`: if `X` has size `≤ 2 ^ N` (`1 ≤ N`) and `μ` fails each test `x ∈ X` with
probability at most `1 / 3`, then some `12 * N` elements of `μ.weights.support` have strict
majority (`> 6 * N`) passing every test `x ∈ X`. -/
private theorem exists_majority_tuple_of_stdSimplex {α β : Type*}
    (μ : StdSimplex ℝ α) (X : Finset β) {N : ℕ} (hN : 1 ≤ N) (hX : X.card ≤ 2 ^ N)
    (good : β → α → Prop) [∀ x, DecidablePred (good x)]
    (hgood : ∀ x ∈ X, μ.errorProb (fun t => good x t) ≤ 1 / 3) :
    ∃ ts : Fin (12 * N) → α,
      (∀ j, ts j ∈ μ.weights.support) ∧
      ∀ x ∈ X, 6 * N < (Finset.univ.filter fun j : Fin (12 * N) => good x (ts j)).card := by
  classical
  let α' := {t : α // t ∈ μ.weights.support}
  have : Nonempty α' :=
    let ⟨t, ht⟩ := μ.support_weights_nonempty
    ⟨⟨t, ht⟩⟩
  let p : α' → ℝ := fun t => μ.weights t.1
  have hp_nonneg : ∀ t : α', 0 ≤ p t := fun t => μ.weights_nonneg t.1
  have hp_sum : ∑ t : α', p t = 1 := by
    have h1 : ∑ t : α', p t = ∑ t ∈ μ.weights.support, μ.weights t := by
      rw [Finset.sum_coe_sort μ.weights.support (fun t => μ.weights t)]
    rw [h1]
    exact μ.total
  let R := 6 * N
  let M := 2 * R
  have hM : M = 12 * N := by omega
  let bad : β → Finset (Fin M → α') := fun x =>
    Finset.univ.filter fun ω =>
      (Finset.univ.filter fun j : Fin M => good x (ω j).1).card ≤ R
  have hbad_prob : ∀ x ∈ X,
      ∑ ω ∈ bad x, (∏ j : Fin M, p (ω j)) ≤ ((8 : ℝ) / 9) ^ R := by
    intro x hx
    let w : α' → ℝ := fun t => if good x t.1 then 1 else 2
    have hw_sum : ∑ t : α', p t * w t ≤ 4 / 3 := by
      have hdecomp : ∑ t : α', p t * w t =
          (∑ t : α', p t) + μ.errorProb (fun t => good x t) := by
        rw [StdSimplex.errorProb_eq_sum, Finsupp.sum,
          ← Finset.sum_coe_sort μ.weights.support
              (fun t => μ.weights t * if good x t then 0 else 1),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [p, w]
        split_ifs <;> ring
      rw [hdecomp, hp_sum]
      linarith [hgood x hx]
    have htotal : ∑ ω : Fin M → α', (∏ j : Fin M, p (ω j)) * (∏ j : Fin M, w (ω j)) =
        (∑ t : α', p t * w t) ^ M := by
      have hmul : ∑ ω : Fin M → α', (∏ j : Fin M, p (ω j)) * (∏ j : Fin M, w (ω j)) =
          ∑ ω : Fin M → α', ∏ j : Fin M, (p (ω j) * w (ω j)) :=
        Finset.sum_congr rfl fun ω _ => (Finset.prod_mul_distrib).symm
      rw [hmul, ← Fintype.sum_pow (f := fun t : α' => p t * w t)]
    have hweight_ge : ∀ ω ∈ bad x, (2 : ℝ) ^ R ≤ ∏ j : Fin M, w (ω j) := by
      intro ω hω
      have hle : (Finset.univ.filter fun j : Fin M => good x (ω j).1).card ≤ R :=
        (Finset.mem_filter.mp hω).2
      have hcnt := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (fun j => good x (ω j).1)
      rw [Finset.card_univ, Fintype.card_fin] at hcnt
      have hprod : ∏ j : Fin M, w (ω j) =
          (2 : ℝ) ^ (Finset.univ.filter fun j : Fin M => ¬good x (ω j).1).card := by
        simp only [w]
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      rw [hprod]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hmarkov : (2 : ℝ) ^ R * ∑ ω ∈ bad x, ∏ j : Fin M, p (ω j) ≤
        ((4 : ℝ) / 3) ^ M := by
      calc (2 : ℝ) ^ R * ∑ ω ∈ bad x, ∏ j : Fin M, p (ω j)
          = ∑ ω ∈ bad x, (∏ j : Fin M, p (ω j)) * (2 : ℝ) ^ R := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ∑ ω ∈ bad x, (∏ j : Fin M, p (ω j)) * (∏ j : Fin M, w (ω j)) :=
            Finset.sum_le_sum fun ω hω =>
              mul_le_mul_of_nonneg_left (hweight_ge ω hω)
                (Finset.prod_nonneg fun j _ => hp_nonneg (ω j))
        _ ≤ ∑ ω : Fin M → α', (∏ j : Fin M, p (ω j)) * (∏ j : Fin M, w (ω j)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ =>
              mul_nonneg (Finset.prod_nonneg fun j _ => hp_nonneg (ω j))
                (Finset.prod_nonneg fun j _ => by dsimp only [w]; split_ifs <;> norm_num)
        _ = (∑ t : α', p t * w t) ^ M := htotal
        _ ≤ ((4 : ℝ) / 3) ^ M :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun t _ =>
              mul_nonneg (hp_nonneg t) (by dsimp only [w]; split_ifs <;> norm_num)) hw_sum M
    have hpow_eq : ((4 : ℝ) / 3) ^ M = (2 : ℝ) ^ R * ((8 : ℝ) / 9) ^ R := by
      rw [show M = 2 * R by rfl, pow_mul, ← mul_pow]
      ring
    rw [hpow_eq] at hmarkov
    exact le_of_mul_le_mul_left hmarkov (by positivity)
  have hunion_lt : ∑ ω ∈ X.biUnion bad, (∏ j : Fin M, p (ω j)) < 1 := by
    have h1 : ∑ ω ∈ X.biUnion bad, (∏ j : Fin M, p (ω j)) ≤
        ∑ x ∈ X, ∑ ω ∈ bad x, (∏ j : Fin M, p (ω j)) := by
      have hbi : ∀ (S : Finset β),
          ∑ ω ∈ S.biUnion bad, (∏ j : Fin M, p (ω j)) ≤
            ∑ x ∈ S, ∑ ω ∈ bad x, (∏ j : Fin M, p (ω j)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hadd := Finset.sum_union_inter (s₁ := bad a) (s₂ := S.biUnion bad)
              (f := fun ω => ∏ j : Fin M, p (ω j))
            have hinter_nn : 0 ≤ ∑ ω ∈ bad a ∩ S.biUnion bad, ∏ j : Fin M, p (ω j) :=
              Finset.sum_nonneg fun ω _ => Finset.prod_nonneg fun j _ => hp_nonneg (ω j)
            linarith
      exact hbi X
    have h2 : ∑ x ∈ X, ∑ ω ∈ bad x, (∏ j : Fin M, p (ω j)) ≤
        (2 : ℝ) ^ N * ((8 : ℝ) / 9) ^ R := by
      calc ∑ x ∈ X, ∑ ω ∈ bad x, (∏ j : Fin M, p (ω j))
          ≤ ∑ _x ∈ X, ((8 : ℝ) / 9) ^ R := Finset.sum_le_sum hbad_prob
        _ = (X.card : ℝ) * ((8 : ℝ) / 9) ^ R := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ N * ((8 : ℝ) / 9) ^ R :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by positivity)
    have h3 : (2 : ℝ) ^ N * ((8 : ℝ) / 9) ^ R < 1 := by
      have hbase : (2 : ℝ) * ((8 : ℝ) / 9) ^ 6 < 1 := by norm_num
      have hpow : ((2 : ℝ) * ((8 : ℝ) / 9) ^ 6) ^ N < 1 ^ N :=
        pow_lt_pow_left₀ hbase (by positivity) (by omega)
      simpa only [mul_pow, ← pow_mul, one_pow] using hpow
    exact (h1.trans h2).trans_lt h3
  have hsum_all : ∑ ω : Fin M → α', ∏ j : Fin M, p (ω j) = 1 := by
    rw [← Fintype.sum_pow (f := p), hp_sum, one_pow]
  have hex_good : ∃ ω : Fin M → α', ω ∉ X.biUnion bad := by
    by_contra hall
    push Not at hall
    have huniv : X.biUnion bad = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, hsum_all] at hunion_lt
    exact lt_irrefl 1 hunion_lt
  obtain ⟨ω, hω⟩ := hex_good
  refine ⟨fun j => (ω (Fin.cast hM.symm j)).1, fun j => (ω _).2, fun x hx => ?_⟩
  have hnotbad : ω ∉ bad x := fun hb => hω (Finset.mem_biUnion.mpr ⟨x, hx, hb⟩)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotbad
  have hcard_eq : (Finset.univ.filter fun j : Fin (12 * N) =>
      good x (ω (Fin.cast hM.symm j)).1).card =
      (Finset.univ.filter fun j : Fin M => good x (ω j).1).card := by
    refine Finset.card_bij (fun j _ => Fin.cast hM.symm j) (fun j hj => ?_)
      (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h)) (fun j hj => ?_)
    · simpa using hj
    · refine ⟨Fin.cast hM j, ?_, by simp⟩
      simpa using hj
  rwa [hcard_eq]

private theorem log_twelve_mul_add_one_le (N : ℕ) (hN : 1 ≤ N) :
    Nat.log 2 (12 * N) + 1 ≤ 3 * N + 2 := by
  have hlt : 12 * N < 2 ^ (3 * N + 2) := by
    induction N with
    | zero => omega
    | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · norm_num
        · have hprev := ih hm
          have hpow : 2 ^ (3 * (m + 1) + 2) = 8 * 2 ^ (3 * m + 2) := by
            rw [show 3 * (m + 1) + 2 = (3 * m + 2) + 3 by omega, pow_add]; ring
          omega
  have hlog : Nat.log 2 (12 * N) < 3 * N + 2 :=
    Nat.log_lt_of_lt_pow (by omega) hlt
  omega

/-- **Randomized-to-deterministic DQC upper bound** (Section 5, `main.tex:746-751`):
if `D` is a valid `k`-round debate for `f : BitString n → Bool` (`0 < 2 * k + n`) and `T` is a
randomized verifier for `D` with error at most `1 / 3`, then
`dqc f < T.depth + Real.logb 2 (2 * k + n) + 10`. -/
theorem dqc_lt_add_logb_add_ten_of_randomizedVerifier {n k : ℕ} {f : BooleanFunction n}
    (D : ValidDebateSystem f k) (T : RandomizedDecisionTree (Fin (n + 2 * k)) Bool)
    (hT : IsRandomizedVerifier D T (1 / 3)) (hN : 0 < 2 * k + n) :
    (dqc f : ℝ) < (T.depth : ℝ) + Real.logb 2 ((2 * k + n : ℕ) : ℝ) + 10 := by
  classical
  set N := 2 * k + n
  have hlog_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hN)
  -- Case 1: `T.depth = 0`, so every tree in `T.weights.support` is a constant leaf, forcing `f`
  -- to be constant and `dqc f = 0`.
  rcases Nat.eq_zero_or_pos T.depth with hq0 | hq_pos
  · have hconst : ∃ b : Bool, ∀ x : BitString n, f x = b := by
      by_contra hnc
      push Not at hnc
      obtain ⟨x0, hx0⟩ := hnc true
      obtain ⟨x1, hx1⟩ := hnc false
      have hf0 : f x0 = false := Bool.eq_false_iff.mpr hx0
      have hf1 : f x1 = true := by cases h : f x1 <;> simp_all
      let tr0 := play (D.prover0 x0) (D.prover1 x1)
      have hv := D.isValidTranscriptOn_interleaved hf0 hf1
      have he0 : RandomizedDecisionTree.errorProb T D.verifierEval (combineInput x0 tr0) ≤ 1 / 3 :=
        isRandomizedVerifier_iff.mp hT x0 tr0 hv.1
      have he1 : RandomizedDecisionTree.errorProb T D.verifierEval (combineInput x1 tr0) ≤ 1 / 3 :=
        isRandomizedVerifier_iff.mp hT x1 tr0 hv.2
      have hD0 : D.verifierEval (combineInput x0 tr0) = false := by
        rw [ValidDebateSystem.verifierEval_eq]; exact D.prover0_wins x0 hf0 (D.prover1 x1)
      have hD1 : D.verifierEval (combineInput x1 tr0) = true := by
        rw [ValidDebateSystem.verifierEval_eq]; exact D.prover1_wins x1 hf1 (D.prover0 x0)
      have hsum_one :
          RandomizedDecisionTree.errorProb T D.verifierEval (combineInput x0 tr0) +
          RandomizedDecisionTree.errorProb T D.verifierEval (combineInput x1 tr0) = 1 := by
        rw [RandomizedDecisionTree.errorProb_eq_sum, RandomizedDecisionTree.errorProb_eq_sum,
          hD0, hD1, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        calc ∑ t ∈ T.weights.support,
              (T.weights t * (if t.eval (combineInput x0 tr0) = false then 0 else 1) +
               T.weights t * (if t.eval (combineInput x1 tr0) = true then 0 else 1))
            = ∑ t ∈ T.weights.support, T.weights t := by
                refine Finset.sum_congr rfl fun t ht => ?_
                have htd : t.depth = 0 :=
                  Nat.le_zero.mp ((RandomizedDecisionTree.depth_le_depth ht).trans_eq hq0)
                cases t with
                | node _ _ _ => simp at htd
                | leaf b => cases b <;> simp
          _ = 1 := T.total
      linarith
    obtain ⟨b, hb⟩ := hconst
    have hfeq : f = fun _ => b := funext hb
    rw [hfeq, dqc_eq_zero_of_const]
    push_cast
    linarith
  -- Case 2: `1 ≤ T.depth`. Sample `M = 12 * N` trees from `T.weights.support` whose strict
  -- majority agrees with `D.verifierEval` on every valid `(x, tr)`.
  let X : Finset (BitString (n + 2 * k)) :=
    Finset.univ.filter fun z =>
      ∃ x : BitString n, ∃ tr : Transcript k,
        IsValidTranscriptOn D x tr ∧ combineInput x tr = z
  have hX_card : X.card ≤ 2 ^ N := by
    calc X.card ≤ (Finset.univ : Finset (BitString (n + 2 * k))).card := Finset.card_le_univ X
      _ = 2 ^ (n + 2 * k) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ = 2 ^ N := by congr 1; omega
  have hgood_X : ∀ z ∈ X,
      StdSimplex.errorProb (fun t => t.eval z = D.verifierEval z) T ≤ 1 / 3 := by
    intro z hz
    obtain ⟨x, tr, htr, rfl⟩ := (Finset.mem_filter.mp hz).2
    exact isRandomizedVerifier_iff.mp hT x tr htr
  obtain ⟨ts, hts_supp, hts_maj⟩ := exists_majority_tuple_of_stdSimplex T X hN hX_card
    (fun z t => t.eval z = D.verifierEval z) hgood_X
  -- Define the majority verifier `V_maj` on `n + 2 * k` bits.
  let l : List (BooleanFunction (n + 2 * k)) := List.ofFn fun j => (ts j).eval
  let Vmaj : BooleanFunction (n + 2 * k) :=
    fun z => decide (6 * N + 1 ≤ (l.map (· z)).count true)
  -- `Vmaj` agrees with `D.verifierEval` on every valid `(x, tr)` and therefore accepts `x` iff
  -- `f x = true`.
  have hVmaj_valid : ∀ (x : BitString n) (tr : Transcript k),
      IsValidTranscriptOn D x tr →
        Vmaj (combineInput x tr) = D.verifierEval (combineInput x tr) := by
    intro x tr htr
    have hz : combineInput x tr ∈ X :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, tr, htr, rfl⟩
    have hmaj := hts_maj (combineInput x tr) hz
    have hcount_eq : (l.map (· (combineInput x tr))).count true =
        (Finset.univ.filter fun j : Fin (12 * N) =>
          (ts j).eval (combineInput x tr) = true).card := by
      simp only [l, List.map_ofFn, Function.comp_def, List.count_eq_countP, List.countP_ofFn,
        beq_iff_eq, Finset.card_filter]
    simp only [Vmaj, hcount_eq]
    cases hval : D.verifierEval (combineInput x tr)
    · have hcompl := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (12 * N))))
        (fun j => (ts j).eval (combineInput x tr) = false)
      rw [Finset.card_univ, Fintype.card_fin] at hcompl
      have h1 : (Finset.univ.filter fun j : Fin (12 * N) =>
          (ts j).eval (combineInput x tr) = true).card =
          (Finset.univ.filter fun j : Fin (12 * N) =>
          ¬(ts j).eval (combineInput x tr) = false).card := by
        congr 1; ext j; simp
      rw [hval] at hmaj
      have hmaj' : 6 * N < (Finset.univ.filter fun j : Fin (12 * N) =>
          (ts j).eval (combineInput x tr) = false).card := by
        convert hmaj
      rw [h1, decide_eq_false_iff_not]
      omega
    · rw [hval] at hmaj
      have hmaj' : 6 * N < (Finset.univ.filter fun j : Fin (12 * N) =>
          (ts j).eval (combineInput x tr) = true).card := by
        convert hmaj
      rw [decide_eq_true_iff]
      omega
  have hVmaj_acc : ∀ x : BitString n, f x = true ↔ VerifierAccepts Vmaj x := by
    intro x
    have hofList (tr : Transcript k) :
        Fin.append x (listToBitString (2 * k) (List.ofFn (transcriptToBits tr))) =
          combineInput x tr := by
      rw [listToBitString_ofFn]
      funext idx
      refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
      · simp [combineInput_castAdd]
      · simp [combineInput_natAdd]
    constructor
    · intro hfx
      rw [verifierAccepts_iff, ← exists_prover1_iff_alternation_false]
      refine ⟨D.prover1 x, fun A => ?_⟩
      rw [hofList]
      have htr : IsValidTranscriptOn D x (play A (D.prover1 x)) :=
        (isValidTranscriptOn_iff D x _).mpr (Or.inr ⟨hfx, A, rfl⟩)
      rw [hVmaj_valid x _ htr, ValidDebateSystem.verifierEval_eq]
      exact D.prover1_wins x hfx A
    · intro hacc
      by_contra hfx
      have hfx0 : f x = false := Bool.eq_false_iff.mpr hfx
      have hrej : Alternation true (List.replicate (2 * k) 1) fun w =>
          Vmaj (Fin.append x (listToBitString (2 * k) w)) = false := by
        rw [← exists_prover0_iff_alternation_true]
        refine ⟨D.prover0 x, fun B => ?_⟩
        rw [hofList]
        have htr : IsValidTranscriptOn D x (play (D.prover0 x) B) :=
          (isValidTranscriptOn_iff D x _).mpr (Or.inl ⟨hfx0, B, rfl⟩)
        rw [hVmaj_valid x _ htr, ValidDebateSystem.verifierEval_eq]
        exact D.prover0_wins x hfx0 B
      have hnot : ¬ VerifierAccepts Vmaj x := by
        rw [verifierAccepts_iff, not_alternation, Bool.not_false]
        exact (alternation_congr fun w => by simp).mp hrej
      exact hnot hacc
  -- Synthesize `Vmaj` over the De Morgan basis in size `< 2 ^ (T.depth + 6) * N`.
  let s0 : Set (BooleanFunction (n + 2 * k)) :=
    inputs (n + 2 * k) ∪ ({fun _ => false} ∪ {fun _ => true})
  have hconst_synth : Synthesis interpretation (inputs (n + 2 * k))
      ({fun _ => false} ∪ {fun _ => true}) 2 :=
    (Synthesis.const false).union (Synthesis.const true)
  have htrees_synth : Synthesis interpretation s0
      (Set.range fun j : Fin (12 * N) => (ts j).eval)
      (12 * N * (5 * 2 ^ (T.depth - 1) - 4)) := by
    have hfam := Synthesis.family (I := interpretation) (s := s0)
      (fun j : Fin (12 * N) => (ts j).eval)
      (fun _ => 5 * 2 ^ (T.depth - 1) - 4)
      (fun j => synth_decisionTree Set.subset_union_left
        (Set.mem_union_right _ (Set.mem_union_left _ rfl))
        (Set.mem_union_right _ (Set.mem_union_right _ rfl))
        T.depth hq_pos (ts j) (RandomizedDecisionTree.depth_le_depth (hts_supp j)))
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hfam
  have hthresh_synth : Synthesis interpretation (s0 ∪ Set.range fun j : Fin (12 * N) => (ts j).eval)
      {Vmaj} (9 * (12 * N - 1) + (Nat.log 2 (12 * N) + 1)) := by
    have hlen : l.length = 12 * N := by simp [l]
    have ht_lt : 6 * N + 1 < 2 ^ (Nat.log 2 l.length + 1) := by
      have h1 := Nat.lt_pow_succ_log_self Nat.one_lt_two l.length
      omega
    have hth := synth_threshold_linear
      (s := s0 ∪ Set.range fun j : Fin (12 * N) => (ts j).eval)
      (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_left _ rfl)))
      (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_right _ rfl)))
      l (fun f hf => by
        simp only [l, List.mem_ofFn] at hf
        obtain ⟨j, rfl⟩ := hf
        exact Set.mem_union_right _ ⟨j, rfl⟩) ht_lt
    simpa only [hlen] using hth
  have hVmaj_synth : Synthesis interpretation (inputs (n + 2 * k)) {Vmaj}
      (2 + (12 * N * (5 * 2 ^ (T.depth - 1) - 4) +
        (9 * (12 * N - 1) + (Nat.log 2 (12 * N) + 1)))) :=
    hconst_synth.trans (htrees_synth.trans hthresh_synth)
  obtain ⟨c, hc, hc_size⟩ := hVmaj_synth.exists_circuit
  -- Bound `c.size < 2 ^ (T.depth + 6) * N`.
  have hc_lt : c.size < 2 ^ (T.depth + 6) * N := by
    have hlog_le := log_twelve_mul_add_one_le N hN
    have h2q : 2 ^ T.depth = 2 * 2 ^ (T.depth - 1) := by
      conv_lhs => rw [show T.depth = (T.depth - 1) + 1 by omega, pow_succ, mul_comm]
    have hpow6 : 2 ^ (T.depth + 6) * N = 30 * N * 2 ^ T.depth + 34 * N * 2 ^ T.depth := by
      rw [pow_add]; ring
    have hpow_ge1 : 1 ≤ 2 ^ (T.depth - 1) := Nat.one_le_two_pow
    have htrees_le : 12 * N * (5 * 2 ^ (T.depth - 1) - 4) + 48 * N =
        30 * N * 2 ^ T.depth := by
      have hsub : 5 * 2 ^ (T.depth - 1) - 4 + 4 = 5 * 2 ^ (T.depth - 1) := by omega
      calc 12 * N * (5 * 2 ^ (T.depth - 1) - 4) + 48 * N
          = 12 * N * (5 * 2 ^ (T.depth - 1) - 4 + 4) := by ring
        _ = 12 * N * (5 * 2 ^ (T.depth - 1)) := by rw [hsub]
        _ = 30 * N * (2 * 2 ^ (T.depth - 1)) := by ring
        _ = 30 * N * 2 ^ T.depth := by rw [← h2q]
    have h2ge2 : 2 ≤ 2 ^ T.depth := by omega
    have h34 : 68 * N ≤ 34 * N * 2 ^ T.depth := by nlinarith
    omega
  -- Apply Cross-Examination (`lma:cross-examination`).
  have hdqc_le : dqc f ≤ Nat.clog 2 c.size + 3 :=
    dqc_le_clog_size_add_three_of_verifier hVmaj_acc c c.fanInAtMost_two hc
  by_cases hc1 : c.size ≤ 1
  · have hclog0 : Nat.clog 2 c.size = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1
      · simp [h0]
      · simp [h1]
    have h3 : (dqc f : ℝ) ≤ 3 := by
      rw [hclog0] at hdqc_le
      exact_mod_cast hdqc_le
    have hq_real : (1 : ℝ) ≤ (T.depth : ℝ) := by exact_mod_cast hq_pos
    linarith
  · have hgt1 : 1 < c.size := by omega
    have hclog_pos : 0 < Nat.clog 2 c.size := by
      by_contra h0
      have hle := Nat.le_pow_clog Nat.one_lt_two c.size
      have : Nat.clog 2 c.size = 0 := by omega
      rw [this] at hle
      omega
    have hpred_lt : 2 ^ (Nat.clog 2 c.size - 1) < 2 ^ (T.depth + 6) * N :=
      (Nat.pow_pred_clog_lt_self 2 hgt1).trans hc_lt
    have hreal : ((2 : ℝ) ^ (Nat.clog 2 c.size - 1)) <
        (2 : ℝ) ^ (T.depth + 6) * (N : ℝ) := by exact_mod_cast hpred_lt
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hreal
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_sub (Nat.succ_le_of_lt hclog_pos), Nat.cast_one,
      Nat.cast_add, Nat.cast_ofNat] at hlog
    have hdqc_real : (dqc f : ℝ) ≤ (Nat.clog 2 c.size : ℝ) + 3 := by exact_mod_cast hdqc_le
    linarith

/-- Parameterized form of the randomized-to-deterministic DQC bound (`main.tex:746-751`) with an
explicit query-complexity bound `q`. -/
theorem dqc_lt_add_logb_add_ten_of_depth_le {n k q : ℕ} {f : BooleanFunction n}
    (D : ValidDebateSystem f k) (T : RandomizedDecisionTree (Fin (n + 2 * k)) Bool)
    (hT : IsRandomizedVerifier D T (1 / 3)) (hq : T.depth ≤ q) (hN : 0 < 2 * k + n) :
    (dqc f : ℝ) < (q : ℝ) + Real.logb 2 ((2 * k + n : ℕ) : ℝ) + 10 := by
  have h1 := dqc_lt_add_logb_add_ten_of_randomizedVerifier D T hT hN
  have hq_real : (T.depth : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  linarith

/-! ### Joint-hypothesis non-vacuity witnesses on non-degenerate `n = 2` parity -/

/-- Unconditional non-degenerate joint-hypothesis witness on the 2-variable XOR function
`f x = x 0 ^^ x 1` (`n = 2`): exhibits a `DependsOnAll` function, a valid `(0, 2)`-debate
system `D`, a randomized verifier `T` with error `≤ 1 / 3`, and a De Morgan circuit computing `f`,
witnessing simultaneous non-vacuity of the main deterministic, circuit, and randomized theorems. -/
theorem parity2_nonvacuity_witness :
    ∃ (f : BooleanFunction 2) (D : ValidDebateSystem f 0)
      (T : RandomizedDecisionTree (Fin (2 + 2 * 0)) Bool)
      (c : Circuit Boolean.signature 2 1),
      DependsOnAll f ∧
      IsRandomizedVerifier D T (1 / 3) ∧
      c.Computes Boolean.interpretation (single f) ∧
      1 < dqc f ∧
      Real.logb 2 (2 : ℝ) - 3 ≤ (T.depth : ℝ) ∧
      (dqc f : ℝ) < (T.depth : ℝ) + Real.logb 2 ((2 * 0 + 2 : ℕ) : ℝ) + 10 := by
  let f : BooleanFunction 2 := fun x => x 0 ^^ x 1
  have hdep : DependsOnAll f := dependsOnAll_iff.mpr fun i => dependsOnCoord_iff.mpr <| by
    refine ⟨fun _ => false, ?_⟩
    fin_cases i <;> decide
  obtain ⟨D, _⟩ := isValidDebate_iff.mp (exists_trivial_validDebate f)
  let T : RandomizedDecisionTree (Fin (2 + 2 * 0)) Bool := StdSimplex.single D.verifier
  have hT : IsRandomizedVerifier D T (1 / 3) := D.isRandomizedVerifier_single (by norm_num)
  obtain ⟨c, hc, _⟩ := exists_computes_size_eq_complexity
    (I := Boolean.interpretation) (f := single f)
  have hlb := lt_two_pow_dqc_of_dependsOnAll hdep
  have hgt1 : 1 < dqc f := by
    by_contra hle
    have : dqc f ≤ 1 := by omega
    have : 2 ^ dqc f ≤ 2 ^ 1 := Nat.pow_le_pow_right Nat.two_pos this
    omega
  exact ⟨f, D, T, c, hdep, hT, hc, hgt1,
    logb_sub_three_le_depth_of_randomizedVerifier (by norm_num) hdep D T hT,
    dqc_lt_add_logb_add_ten_of_randomizedVerifier D T hT (by norm_num)⟩

end Papers.arxiv_2602_08630

end
