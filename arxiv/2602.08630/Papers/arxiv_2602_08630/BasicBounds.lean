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

public import CslibFrontier.Computability.DecisionTree.Leaves
public import Papers.arxiv_2602_08630.Defs
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transcript Compression and Deterministic Query Lower Bound

Formalization of Section 2.1 of arXiv:2602.08630 (*Debate is efficient with your time*):

* **Lemma `lem:up_transcript`** (`exists_validDebate_rounds_le_two_pow`,
  `exists_validDebate_rounds_le_two_pow_sub_one`): any valid `(k, ℓ)`-debate for `f` can be
  compressed to a valid `(k', ℓ)`-debate with `k' ≤ 2 ^ ℓ - 1 ≤ 2 ^ ℓ`.
* **Remark 2** (`inputWire_mem_allQueries_of_dependsOnCoord`): if `f` depends on coordinate `i`,
  every valid debate verifier for `f` must query input bit `x_i` on some branch.
* **Corollary `obs:lower_bound`** (`lt_two_pow_dqc_of_dependsOnAll`,
  `logb_le_dqc_of_dependsOnAll`): if `f : BitString n → Bool` depends on all `n` variables, then
  `n < 2 ^ dqc f` and (for `0 < n`) `Real.logb 2 n ≤ dqc f`.
* **Remark 4** (`isValidDebate_of_alternation_true`): swapping the starting player (Prover 1
  first) preserves query complexity using one additional dummy round.
-/

public section

namespace Papers.arxiv_2602_08630

open Cslib Cslib.Complexity

/-! ### Deleting an unqueried round (Lemma `lem:up_transcript`) -/

/-- Insert a pair of bits `a, b` at round `j₀` of a `(2 * k)`-bit transcript list. -/
private def insertRoundList (j₀ : ℕ) (a b : Bool) (w : List Bool) : List Bool :=
  w.take (2 * j₀) ++ [a, b] ++ w.drop (2 * j₀)

/-- Deleting a round whose two bits do not affect the predicate preserves alternating acceptance. -/
private theorem alternation_delete_round {k : ℕ} (j₀ : Fin (k + 1))
    (P : List Bool → Prop) (Q : List Bool → Prop)
    (hPQ : ∀ w : List Bool, w.length = 2 * k → ∀ a b : Bool,
      P (insertRoundList j₀.val a b w) ↔ Q w) :
    Alternation false (List.replicate (2 * (k + 1)) 1) P ↔
      Alternation false (List.replicate (2 * k) 1) Q := by
  rcases j₀ with ⟨j, hj⟩
  induction k generalizing P Q j with
  | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      have h2 : List.replicate (2 * 1) 1 = [1, 1] := rfl
      rw [h2, alternation_false_one_cons]
      simp only [alternation_true_one_cons, Nat.mul_zero, List.replicate_zero, alternation_nil]
      constructor
      · intro h
        obtain ⟨b, hb⟩ := h false
        exact (hPQ [] rfl false b).mp hb
      · intro hQ a
        exact ⟨false, (hPQ [] rfl a false).mpr hQ⟩
  | succ k ih =>
      have hstep : ∀ (m : ℕ) (R : List Bool → Prop),
          Alternation false (List.replicate (2 * (m + 1)) 1) R ↔
            ∀ a : Bool, ∃ b : Bool,
              Alternation false (List.replicate (2 * m) 1) fun v => R (a :: b :: v) := fun m R => by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.replicate_succ,
          alternation_false_one_cons]
        simp only [List.replicate_succ, alternation_true_one_cons]
      rcases j with _ | j
      · rw [hstep (k + 1) P]
        have heq (a b : Bool) :
            Alternation false (List.replicate (2 * (k + 1)) 1) (fun v => P (a :: b :: v)) ↔
              Alternation false (List.replicate (2 * (k + 1)) 1) Q := by
          refine alternation_congr_of_length fun w hw => ?_
          rw [sum_replicate_one] at hw
          simpa [insertRoundList] using hPQ w hw a b
        simp only [heq]
        exact ⟨fun h => (h false).choose_spec, fun h _ => ⟨false, h⟩⟩
      · rw [hstep (k + 1) P, hstep k Q]
        refine forall_congr' fun a => exists_congr fun b => ?_
        refine ih (fun v => P (a :: b :: v)) (fun v => Q (a :: b :: v)) j (by omega) ?_
        intro w hw a' b'
        have hins : insertRoundList (j + 1) a' b' (a :: b :: w) =
            a :: b :: insertRoundList j a' b' w := by
          simp [insertRoundList, show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
        rw [← hins]
        exact hPQ (a :: b :: w) (by simp [hw]; omega) a' b'

/-- Map a wire index of an `(n + 2 * (k + 1))`-bit verifier input that does not belong to round
`j₀` into `Fin (n + 2 * k)`. -/
private def compressWire {n k : ℕ} (j₀ : Fin (k + 1)) (w : Fin (n + 2 * (k + 1)))
    (hw0 : w ≠ prover0Wire j₀) (hw1 : w ≠ prover1Wire j₀) : Fin (n + 2 * k) :=
  if hlt : w.val < n then
    ⟨w.val, by omega⟩
  else if hbefore : w.val < n + 2 * j₀.val then
    ⟨w.val, by omega⟩
  else
    have hge : n + 2 * j₀.val + 2 ≤ w.val := by
      by_contra h
      have hne0 : w.val ≠ n + 2 * j₀.val := fun heq =>
        hw0 (Fin.ext (heq.trans (prover0Wire_val j₀).symm))
      have hne1 : w.val ≠ n + 2 * j₀.val + 1 := fun heq =>
        hw1 (Fin.ext (heq.trans (prover1Wire_val j₀).symm))
      omega
    ⟨w.val - 2, by omega⟩

private theorem combine_compressWire {n k : ℕ} (j₀ : Fin (k + 1))
    (x : BitString n) {w : List Bool} (hw : w.length = 2 * k) (a b : Bool)
    (idx : Fin (n + 2 * (k + 1))) (h0 : idx ≠ prover0Wire j₀) (h1 : idx ≠ prover1Wire j₀) :
    Fin.append x (listToBitString (2 * k) w) (compressWire j₀ idx h0 h1) =
      Fin.append x (listToBitString (2 * (k + 1)) (insertRoundList j₀.val a b w)) idx := by
  unfold compressWire
  split_ifs with hlt hbefore
  · have hleft1 : (⟨idx.val, by omega⟩ : Fin (n + 2 * k)) = Fin.castAdd (2 * k) ⟨idx.val, hlt⟩ :=
      Fin.ext rfl
    have hleft2 : idx = Fin.castAdd (2 * (k + 1)) ⟨idx.val, hlt⟩ := Fin.ext rfl
    calc Fin.append x (listToBitString (2 * k) w) ⟨idx.val, by omega⟩
        = Fin.append x (listToBitString (2 * k) w) (Fin.castAdd (2 * k) ⟨idx.val, hlt⟩) :=
          congrArg _ hleft1
      _ = x ⟨idx.val, hlt⟩ := Fin.append_left _ _ _
      _ = Fin.append x (listToBitString (2 * (k + 1)) (insertRoundList j₀.val a b w))
            (Fin.castAdd (2 * (k + 1)) ⟨idx.val, hlt⟩) := (Fin.append_left _ _ _).symm
      _ = Fin.append x (listToBitString (2 * (k + 1)) (insertRoundList j₀.val a b w)) idx :=
          congrArg _ hleft2.symm
  · have hr1 : (⟨idx.val, by omega⟩ : Fin (n + 2 * k)) =
        Fin.natAdd n ⟨idx.val - n, by omega⟩ := Fin.ext (by dsimp; omega)
    have hr2 : idx = Fin.natAdd n ⟨idx.val - n, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx : idx.val - n < (w.take (2 * j₀.val)).length := by
      rw [List.length_take]; omega
    calc Fin.append x (listToBitString (2 * k) w) ⟨idx.val, by omega⟩
        = Fin.append x (listToBitString (2 * k) w) (Fin.natAdd n ⟨idx.val - n, by omega⟩) :=
          congrArg _ hr1
      _ = listToBitString (2 * k) w ⟨idx.val - n, by omega⟩ := Fin.append_right _ _ _
      _ = listToBitString (2 * (k + 1)) (insertRoundList j₀.val a b w) ⟨idx.val - n, by omega⟩ := by
          simp only [listToBitString_eq, insertRoundList, List.getD_eq_getElem?_getD]
          rw [List.append_assoc, List.getElem?_append_left hidx,
            List.getElem?_take_of_lt (by omega)]
      _ = Fin.append x (listToBitString (2 * (k + 1)) (insertRoundList j₀.val a b w))
            (Fin.natAdd n ⟨idx.val - n, by omega⟩) := (Fin.append_right _ _ _).symm
      _ = Fin.append x (listToBitString (2 * (k + 1)) (insertRoundList j₀.val a b w)) idx :=
          congrArg _ hr2.symm
  · have hge : n + 2 * j₀.val + 2 ≤ idx.val := by
      by_contra h
      have hne0 : idx.val ≠ n + 2 * j₀.val := fun heq =>
        h0 (Fin.ext (heq.trans (prover0Wire_val j₀).symm))
      have hne1 : idx.val ≠ n + 2 * j₀.val + 1 := fun heq =>
        h1 (Fin.ext (heq.trans (prover1Wire_val j₀).symm))
      omega
    have hr1 : (⟨idx.val - 2, by omega⟩ : Fin (n + 2 * k)) =
        Fin.natAdd n ⟨idx.val - 2 - n, by omega⟩ := Fin.ext (by dsimp; omega)
    have hr2 : idx = Fin.natAdd n ⟨idx.val - n, by omega⟩ := Fin.ext (by dsimp; omega)
    have hpref : (w.take (2 * j₀.val) ++ [a, b]).length = 2 * j₀.val + 2 := by
      rw [List.length_append, List.length_take]; simp; omega
    have hge' : (w.take (2 * j₀.val) ++ [a, b]).length ≤ idx.val - n := by omega
    calc Fin.append x (listToBitString (2 * k) w) ⟨idx.val - 2, by omega⟩
        = Fin.append x (listToBitString (2 * k) w) (Fin.natAdd n ⟨idx.val - 2 - n, by omega⟩) :=
          congrArg _ hr1
      _ = listToBitString (2 * k) w ⟨idx.val - 2 - n, by omega⟩ := Fin.append_right _ _ _
      _ = listToBitString (2 * (k + 1)) (insertRoundList j₀.val a b w) ⟨idx.val - n, by omega⟩ := by
          simp only [listToBitString_eq, insertRoundList, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right hge', List.getElem?_drop]
          congr 2
          rw [hpref]
          omega
      _ = Fin.append x (listToBitString (2 * (k + 1)) (insertRoundList j₀.val a b w))
            (Fin.natAdd n ⟨idx.val - n, by omega⟩) := (Fin.append_right _ _ _).symm
      _ = Fin.append x (listToBitString (2 * (k + 1)) (insertRoundList j₀.val a b w)) idx :=
          congrArg _ hr2.symm

/-- Compress a decision tree by removing round `j₀` when neither of its bits is queried. -/
private def compressTree {n k : ℕ} (j₀ : Fin (k + 1)) :
    (t : DecisionTree (Fin (n + 2 * (k + 1))) Bool) →
    prover0Wire j₀ ∉ t.allQueries → prover1Wire j₀ ∉ t.allQueries →
    DecisionTree (Fin (n + 2 * k)) Bool
  | .leaf b, _, _ => .leaf b
  | .node w t₀ t₁, h0, h1 =>
      have hw0 : w ≠ prover0Wire j₀ := fun heq => h0 (by simp [DecisionTree.allQueries, heq])
      have hw1 : w ≠ prover1Wire j₀ := fun heq => h1 (by simp [DecisionTree.allQueries, heq])
      have hl0 : prover0Wire j₀ ∉ t₀.allQueries := fun hm =>
        h0 (by simp [DecisionTree.allQueries, hm])
      have hl1 : prover1Wire j₀ ∉ t₀.allQueries := fun hm =>
        h1 (by simp [DecisionTree.allQueries, hm])
      have hr0 : prover0Wire j₀ ∉ t₁.allQueries := fun hm =>
        h0 (by simp [DecisionTree.allQueries, hm])
      have hr1 : prover1Wire j₀ ∉ t₁.allQueries := fun hm =>
        h1 (by simp [DecisionTree.allQueries, hm])
      .node (compressWire j₀ w hw0 hw1) (compressTree j₀ t₀ hl0 hl1) (compressTree j₀ t₁ hr0 hr1)

private theorem depth_compressTree {n k : ℕ} (j₀ : Fin (k + 1))
    (t : DecisionTree (Fin (n + 2 * (k + 1))) Bool)
    (h0 : prover0Wire j₀ ∉ t.allQueries) (h1 : prover1Wire j₀ ∉ t.allQueries) :
    (compressTree j₀ t h0 h1).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node w t₀ t₁ ih₀ ih₁ =>
      simp only [compressTree, DecisionTree.depth_node, ih₀, ih₁]

private theorem eval_compressTree {n k : ℕ} (j₀ : Fin (k + 1))
    (t : DecisionTree (Fin (n + 2 * (k + 1))) Bool)
    (h0 : prover0Wire j₀ ∉ t.allQueries) (h1 : prover1Wire j₀ ∉ t.allQueries)
    (x : BitString n) {w : List Bool} (hw : w.length = 2 * k) (a b : Bool) :
    (compressTree j₀ t h0 h1).eval (Fin.append x (listToBitString (2 * k) w)) =
      t.eval (Fin.append x (listToBitString (2 * (k + 1)) (insertRoundList j₀.val a b w))) := by
  induction t with
  | leaf c => rfl
  | node idx t₀ t₁ ih₀ ih₁ =>
      simp only [compressTree, DecisionTree.eval_node, combine_compressWire j₀ x hw a b,
        ih₀, ih₁]

/-- Deleting one unqueried round yields a valid `(k, ℓ)`-debate with the same verifier depth. -/
private theorem delete_unqueried_round {n k : ℕ} {f : BooleanFunction n}
    (D : ValidDebateSystem f (k + 1)) (j₀ : Fin (k + 1))
    (h0 : prover0Wire j₀ ∉ D.verifier.allQueries)
    (h1 : prover1Wire j₀ ∉ D.verifier.allQueries) :
    IsValidDebate f k D.verifier.depth := by
  let M' := compressTree j₀ D.verifier h0 h1
  refine isValidDebate_of_verifierAccepts M' (depth_compressTree j₀ D.verifier h0 h1).le ?_
  intro x
  have hD := (nonempty_validDebateSystem_iff D.verifier).mp ⟨D, rfl⟩ x
  rw [hD, verifierAccepts_iff, verifierAccepts_iff]
  exact alternation_delete_round j₀ _ _ fun w hw a b => by
    rw [← eval_compressTree j₀ D.verifier h0 h1 x hw a b]

/-- Every decision tree of depth `≤ ℓ` queries at most `2 ^ ℓ - 1` distinct variables. -/
theorem card_allQueries_le_two_pow_sub_one {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) :
    t.allQueries.card ≤ 2 ^ t.depth - 1 := by
  have h1 := t.card_allQueries_le_nodeCount
  have h2 := t.leafCount_eq_nodeCount_add_one
  have h3 := t.leafCount_le_two_pow_depth
  omega

/-- If a `k`-round debate has more rounds than variables queried by its verifier, some round has
neither Prover 0's nor Prover 1's bit queried. -/
private theorem exists_unqueried_round {n k : ℕ} (t : DecisionTree (Fin (n + 2 * k)) Bool)
    (hk : t.allQueries.card < k) :
    ∃ j₀ : Fin k, prover0Wire j₀ ∉ t.allQueries ∧ prover1Wire j₀ ∉ t.allQueries := by
  by_contra hall
  push Not at hall
  have hchoice : ∀ j : Fin k, ∃ w ∈ t.allQueries, w = prover0Wire j ∨ w = prover1Wire j := by
    intro j
    by_cases h0 : prover0Wire j ∈ t.allQueries
    · exact ⟨prover0Wire j, h0, Or.inl rfl⟩
    · exact ⟨prover1Wire j, hall j h0, Or.inr rfl⟩
  choose g hgmem hgwire using hchoice
  have hinj : Function.Injective g := by
    intro j₁ j₂ hgeq
    have hval := congrArg Fin.val hgeq
    rcases hgwire j₁ with h1 | h1 <;> rcases hgwire j₂ with h2 | h2
    · rw [h1, h2, prover0Wire_val, prover0Wire_val] at hval; exact Fin.ext (by omega)
    · rw [h1, h2, prover0Wire_val, prover1Wire_val] at hval; omega
    · rw [h1, h2, prover1Wire_val, prover0Wire_val] at hval; omega
    · rw [h1, h2, prover1Wire_val, prover1Wire_val] at hval; exact Fin.ext (by omega)
  have hcard : k ≤ t.allQueries.card := by
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ t.allQueries.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ => hgmem j)
  omega

/-- Sharp form of **Lemma `lem:up_transcript`** (`main.tex:237-240`): any valid `(k, ℓ)`-debate
for `f` can be compressed to a valid `(k', ℓ)`-debate with `k' ≤ 2 ^ ℓ - 1`. -/
theorem exists_validDebate_rounds_le_two_pow_sub_one {n k ℓ : ℕ} {f : BooleanFunction n}
    (h : IsValidDebate f k ℓ) :
    ∃ k' ≤ 2 ^ ℓ - 1, IsValidDebate f k' ℓ := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _, h⟩
  | succ k ih =>
      obtain ⟨D, hd⟩ := isValidDebate_iff.mp h
      by_cases hk : k + 1 ≤ 2 ^ ℓ - 1
      · exact ⟨k + 1, hk, isValidDebate_iff.mpr ⟨D, hd⟩⟩
      · have hq : D.verifier.allQueries.card < k + 1 := by
          have h1 := card_allQueries_le_two_pow_sub_one D.verifier
          have h2 : 2 ^ D.verifier.depth ≤ 2 ^ ℓ := Nat.pow_le_pow_right Nat.two_pos hd
          omega
        obtain ⟨j₀, h0, h1⟩ := exists_unqueried_round D.verifier hq
        obtain ⟨D', hd'⟩ := isValidDebate_iff.mp (delete_unqueried_round D j₀ h0 h1)
        exact ih (isValidDebate_iff.mpr ⟨D', hd'.trans hd⟩)

/-- **Lemma `lem:up_transcript`** (`main.tex:237-240`): if `f` has a valid `(k, ℓ)`-debate system,
then `f` has a valid `(k', ℓ)`-debate system with `k' ≤ 2 ^ ℓ`. -/
theorem exists_validDebate_rounds_le_two_pow {n k ℓ : ℕ} {f : BooleanFunction n}
    (h : IsValidDebate f k ℓ) :
    ∃ k' ≤ 2 ^ ℓ, IsValidDebate f k' ℓ := by
  obtain ⟨k', hk', h'⟩ := exists_validDebate_rounds_le_two_pow_sub_one h
  exact ⟨k', hk'.trans (Nat.sub_le _ _), h'⟩

/-! ### Deterministic lower bound (Remark 2 and Corollary `obs:lower_bound`) -/

/-- **Remark 2 (`main.tex:210`)**: if `f` depends on coordinate `i`, then every valid debate
verifier for `f` must contain input wire `x_i` among its queried variables. -/
theorem inputWire_mem_allQueries_of_dependsOnCoord {n k : ℕ} {f : BooleanFunction n}
    (D : ValidDebateSystem f k) {i : Fin n} (hi : DependsOnCoord f i) :
    inputWire i ∈ D.verifier.allQueries := by
  obtain ⟨w₀, w₁, hdiff, h0, h1⟩ := exists_flip_pair_of_dependsOnCoord hi
  let tr := play (D.prover0 w₀) (D.prover1 w₁)
  have hv0 : D.verifier.eval (combineInput w₀ tr) = false := D.prover0_wins w₀ h0 (D.prover1 w₁)
  have hv1 : D.verifier.eval (combineInput w₁ tr) = true := D.prover1_wins w₁ h1 (D.prover0 w₀)
  by_contra hnot
  have hagree : ∀ q ∈ D.verifier.queries (combineInput w₀ tr),
      combineInput w₁ tr q = combineInput w₀ tr q := by
    intro q hq
    have hq_all : q ∈ D.verifier.allQueries := D.verifier.queries_subset_allQueries _ hq
    have hq_ne : q ≠ inputWire i := fun heq => hnot (heq ▸ hq_all)
    revert hq_ne
    refine Fin.addCases (fun a hq_ne => ?_) (fun a _ => ?_) q
    · have ha : a ≠ i := fun heq => hq_ne (by subst heq; exact Fin.ext (inputWire_val a).symm)
      simp only [combineInput_castAdd]
      exact (hdiff a ha).symm
    · simp only [combineInput_natAdd]
  have heq := D.verifier.eval_eq_of_forall_mem_queries hagree
  rw [hv1, hv0] at heq
  exact Bool.noConfusion heq

/-- Sharp natural-number form of **Corollary `obs:lower_bound`** (`main.tex:301-304`): if
`f : BitString n → Bool` depends on all `n` of its variables, then `n < 2 ^ dqc f`. -/
theorem lt_two_pow_dqc_of_dependsOnAll {n : ℕ} {f : BooleanFunction n} (hf : DependsOnAll f) :
    n < 2 ^ dqc f := by
  obtain ⟨k, hk⟩ := exists_validDebate_depth_eq_dqc f
  obtain ⟨D, hd⟩ := isValidDebate_iff.mp hk
  have hsub : Finset.univ.image (@inputWire n k) ⊆ D.verifier.allQueries := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact inputWire_mem_allQueries_of_dependsOnCoord D (dependsOnAll_iff.mp hf i)
  have hcard : n ≤ D.verifier.allQueries.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (Finset.univ.image (@inputWire n k)).card :=
          (Finset.card_image_of_injective _ inputWire_injective).symm
      _ ≤ D.verifier.allQueries.card := Finset.card_le_card hsub
  have h1 := card_allQueries_le_two_pow_sub_one D.verifier
  have h2 : 2 ^ D.verifier.depth ≤ 2 ^ dqc f := Nat.pow_le_pow_right Nat.two_pos hd
  have hpos : 0 < 2 ^ dqc f := Nat.two_pow_pos _
  omega

/-- Strict real logarithmic form of **Corollary `obs:lower_bound`**: for `0 < n`, if `f` depends
on all `n` variables then `Real.logb 2 n < dqc f`. -/
theorem logb_lt_dqc_of_dependsOnAll {n : ℕ} {f : BooleanFunction n}
    (hf : DependsOnAll f) (hn : 0 < n) :
    Real.logb 2 (n : ℝ) < (dqc f : ℝ) := by
  have hlt : (n : ℝ) < (2 : ℝ) ^ dqc f := by
    exact_mod_cast lt_two_pow_dqc_of_dependsOnAll hf
  have hlog : Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ dqc f) :=
    Real.logb_lt_logb one_lt_two (by exact_mod_cast hn) hlt
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog

/-- **Corollary `obs:lower_bound`** (`main.tex:301-304`): for any Boolean function
`f : BitString n → Bool` (`0 < n`) that depends on all of its variables, `dqc f ≥ log₂ n`. -/
theorem logb_le_dqc_of_dependsOnAll {n : ℕ} {f : BooleanFunction n}
    (hf : DependsOnAll f) (hn : 0 < n) :
    Real.logb 2 (n : ℝ) ≤ (dqc f : ℝ) :=
  (logb_lt_dqc_of_dependsOnAll hf hn).le

/-! ### Swapping the starting player (Remark 4, `main.tex:230`) -/

/-- Prepending a dummy universal bit and appending a dummy existential bit turns an
`Alternation true` (`∃∀…`) game of `2 * k` moves into an `Alternation false` (`∀∃…`) game of
`2 * (k + 1)` moves. -/
theorem alternation_false_pad_of_alternation_true {k : ℕ} (P : List Bool → Prop) :
    Alternation false (List.replicate (2 * (k + 1)) 1)
        (fun w => P ((w.drop 1).take (2 * k))) ↔
      Alternation true (List.replicate (2 * k) 1) P := by
  rw [show 2 * (k + 1) = 1 + (2 * k + 1) by omega, List.replicate_add, List.replicate_one,
    List.singleton_append, alternation_false_one_cons]
  have htail (a : Bool) :
      Alternation true (List.replicate (2 * k + 1) 1)
          (fun v => P (((a :: v).drop 1).take (2 * k))) ↔
        Alternation true (List.replicate (2 * k) 1) P := by
    simp only [List.drop_succ_cons, List.drop_zero]
    have hsplit : List.replicate (2 * k + 1) 1 = List.replicate (2 * k) 1 ++ [1] := by
      rw [List.replicate_add, List.replicate_one]
    rw [hsplit]
    have hpad : ∀ (m : ℕ) (q : Bool) (R : List Bool → Prop),
        Alternation q (List.replicate m 1 ++ [1]) (fun z => R (z.take m)) ↔
          Alternation q (List.replicate m 1) R := by
      intro m
      induction m with
      | zero =>
          intro q R
          cases q <;> simp [alternation_true_one_cons, alternation_false_one_cons]
      | succ m ih =>
          intro q R
          cases q
          · simp only [List.replicate_succ, List.cons_append, alternation_false_one_cons]
            exact forall_congr' fun b => ih true fun v => R (b :: v)
          · simp only [List.replicate_succ, List.cons_append, alternation_true_one_cons]
            exact exists_congr fun b => ih false fun v => R (b :: v)
    exact hpad (2 * k) true P
  simp only [htail]
  exact ⟨fun h => h false, fun h _ => h⟩

/-- **Remark 4 (`main.tex:230`)**: a verifier decision tree `M` for a `2 * k`-move debate where
Prover 1 moves first (`Alternation true`) yields a valid `(k + 1, M.depth)`-debate where Prover 0
moves first, with zero extra queries. -/
theorem isValidDebate_of_alternation_true {n k : ℕ} {f : BooleanFunction n}
    (M : DecisionTree (Fin (n + 2 * k)) Bool)
    (h : ∀ x : BitString n, f x = true ↔
      Alternation true (List.replicate (2 * k) 1) fun w =>
        M.eval (Fin.append x (listToBitString (2 * k) w)) = true) :
    IsValidDebate f (k + 1) M.depth := by
  let shift : Fin (n + 2 * k) → Fin (n + 2 * (k + 1)) := fun idx =>
    Fin.addCases (fun i => Fin.castAdd (2 * (k + 1)) i)
      (fun j => Fin.natAdd n ⟨j.val + 1, by omega⟩) idx
  let M' : DecisionTree (Fin (n + 2 * (k + 1))) Bool := M.mapQueries shift
  refine isValidDebate_of_verifierAccepts M' (by simp [M']) ?_
  intro x
  rw [h x, verifierAccepts_iff, ← alternation_false_pad_of_alternation_true]
  refine alternation_congr_of_length fun w hw => ?_
  rw [sum_replicate_one] at hw
  simp only [M', DecisionTree.eval_mapQueries]
  have hcomp : Fin.append x (listToBitString (2 * (k + 1)) w) ∘ shift =
      Fin.append x (listToBitString (2 * k) ((w.drop 1).take (2 * k))) := by
    funext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp [shift]
    · simp only [Function.comp_apply, shift, Fin.addCases_right, Fin.append_right,
        listToBitString_eq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt,
        List.getElem?_drop, Nat.add_comm 1 j.val]
  rw [hcomp]

end Papers.arxiv_2602_08630

end
