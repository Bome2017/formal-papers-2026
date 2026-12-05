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
import Cslib.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PSPACE/poly Characterization of `O(log n)` Debate Query Complexity

Formalization of Section 4.2 and the Introduction theorem of arXiv:2602.08630
(*Debate is efficient with your time*, `main.tex:119-121, 459-510`):

* **Lemma `lem:pspace-upper`** (`mem_logDQC_of_mem_pspacePoly`): every language in
  `PSPACE/poly` has `O(log n)` Debate Query Complexity (`PSPACEPoly encBits ⊆ LogDQC`).
* **Lemma `lem:pspace-lower`** (`mem_pspacePoly_of_mem_logDQC`): every language with
  `O(log n)` Debate Query Complexity lies in `PSPACE/poly` (`LogDQC ⊆ PSPACEPoly encBits`).
* **Theorem `thm:pspace-characterisation`** (`mem_pspacePoly_iff_mem_logDQC`,
  `pspacePoly_eq_logDQC`): `PSPACE/poly = {L : DQC(L) = O(log n)}`.
-/

public section

namespace Papers.arxiv_2602_08630

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Helper lemmas for shifting alternating quantifiers between `true` and `false` -/

/-- Shifting an `Alternation true` game of `2 * r` single-bit moves to an `Alternation false` game
of `2 * (r + 1)` single-bit moves by ignoring the leading universal bit and the trailing
existential bit. -/
private theorem alternation_true_iff_false_shift (r : ℕ) (P : List Bool → Prop) :
    Alternation true (List.replicate (2 * r) 1) P ↔
      Alternation false (List.replicate (2 * (r + 1)) 1) fun w => P ((w.drop 1).take (2 * r)) := by
  have hsplit : List.replicate (2 * (r + 1)) 1 =
      1 :: (List.replicate (2 * r) 1 ++ [1]) := by
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, List.replicate_succ]
    congr 1
    rw [← List.replicate_one, ← List.replicate_add]
  rw [hsplit, alternation_false_one_cons]
  have hinner (a : Bool) :
      Alternation true (List.replicate (2 * r) 1 ++ [1])
          (fun v => P (((a :: v).drop 1).take (2 * r))) ↔
        Alternation true (List.replicate (2 * r) 1) P := by
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [alternation_append_iff (fun z => by
      rw [sum_replicate_one, List.take_take, min_self])]
    refine alternation_congr_of_length fun z hz => ?_
    rw [sum_replicate_one] at hz
    rw [List.take_of_length_le hz.le]
  simp only [hinner]
  exact ⟨fun h _ => h, fun h => h false⟩

/-- Shifting an `Alternation false` game of `2 * k` single-bit moves to an `Alternation true` game
of `2 * M` single-bit moves (for `k + 1 ≤ M`) by ignoring the leading existential bit and all
trailing bits beyond position `2 * k`. -/
private theorem alternation_false_iff_true_shift {k M : ℕ} (hM : k + 1 ≤ M)
    (P : List Bool → Prop) :
    Alternation false (List.replicate (2 * k) 1) P ↔
      Alternation true (List.replicate (2 * M) 1) fun w => P ((w.drop 1).take (2 * k)) := by
  have hsplit : List.replicate (2 * M) 1 =
      1 :: (List.replicate (2 * k) 1 ++ List.replicate (2 * M - (2 * k + 1)) 1) := by
    have hsum : 2 * M = (2 * k + (2 * M - (2 * k + 1))) + 1 := by omega
    conv_lhs => rw [hsum, List.replicate_succ, List.replicate_add]
  rw [hsplit, alternation_true_one_cons]
  have hinner (a : Bool) :
      Alternation false (List.replicate (2 * k) 1 ++ List.replicate (2 * M - (2 * k + 1)) 1)
          (fun v => P (((a :: v).drop 1).take (2 * k))) ↔
        Alternation false (List.replicate (2 * k) 1) P := by
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [alternation_append_iff (fun z => by
      rw [sum_replicate_one, List.take_take, min_self])]
    refine alternation_congr_of_length fun z hz => ?_
    rw [sum_replicate_one] at hz
    rw [List.take_of_length_le hz.le]
  simp only [hinner]
  exact ⟨fun h => ⟨false, h⟩, fun ⟨_, h⟩ => h⟩

/-! ### Lemma `lem:pspace-upper` (`PSPACE/poly ⊆ LogDQC`) -/

/-- Input-and-constant substitution producing `frame (frame adv ++ x) ++ w_game` from
`(x, w_shift)` where `w_game = (w_shift.drop 1).take (2 * r)`. -/
private def adviceGameWiring (adv : List Bool) (n r : ℕ) :
    Fin (2 * (2 * adv.length + 1 + n) + 1 + 2 * r) → Fin (n + 2 * (r + 1)) ⊕ Bool :=
  let u := frame adv
  let Ls := u.length + n
  fun j =>
    if h1 : j.val < 2 * Ls then
      if j.val % 2 = 0 then .inr true
      else if h2 : j.val / 2 < u.length then .inr u[j.val / 2]
      else .inl (Fin.castAdd (2 * (r + 1)) ⟨j.val / 2 - u.length, by
        have hu : u.length = 2 * adv.length + 1 := length_frame adv
        omega⟩)
    else if h3 : j.val = 2 * Ls then .inr false
    else .inl (Fin.natAdd n ⟨j.val - (2 * Ls + 1) + 1, by
      have hu : u.length = 2 * adv.length + 1 := length_frame adv
      have := j.isLt
      omega⟩)

private theorem ofFn_substitute_adviceGameWiring (adv : List Bool) {n r : ℕ}
    (x : BitString n) {w : List Bool} (hw : w.length = 2 * (r + 1)) :
    List.ofFn (substitute (adviceGameWiring adv n r)
        (Fin.append x (listToBitString (2 * (r + 1)) w))) =
      frame (frame adv ++ List.ofFn x) ++ (w.drop 1).take (2 * r) := by
  have hu : (frame adv).length = 2 * adv.length + 1 := length_frame adv
  have hLs : (frame adv).length + n = 2 * adv.length + 1 + n := by omega
  have hlen : (frame (frame adv ++ List.ofFn x) ++ (w.drop 1).take (2 * r)).length =
      2 * (2 * adv.length + 1 + n) + 1 + 2 * r := by
    simp [length_frame, hw]; omega
  refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun j h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  rw [List.getElem_ofFn]
  have hflen : (frame (frame adv ++ List.ofFn x)).length = 2 * ((frame adv).length + n) + 1 := by
    simp [length_frame]
  by_cases hj : j < 2 * ((frame adv).length + n) + 1
  · have hj_frame : j < (frame (frame adv ++ List.ofFn x)).length := by omega
    rw [List.getElem_append_left hj_frame, getElem_frame]
    dsimp only [substitute, adviceGameWiring]
    by_cases h1 : j < 2 * ((frame adv).length + n)
    · have h1' : j < 2 * (frame adv ++ List.ofFn x).length := by simp; omega
      simp only [h1, h1', dite_true]
      by_cases hev : j % 2 = 0
      · simp [hev]
      · simp only [hev, ↓reduceIte]
        by_cases h2 : j / 2 < (frame adv).length
        · simp only [h2, dite_true, Sum.elim_inr, id_eq, List.getElem_append_left h2]
        · simp only [h2, dite_false, Sum.elim_inl, Fin.append_left]
          rw [List.getElem_append_right (Nat.le_of_not_lt h2), List.getElem_ofFn]
    · have hjeq : j = 2 * ((frame adv).length + n) := by omega
      have h1' : ¬j < 2 * (frame adv ++ List.ofFn x).length := by simp; omega
      simp only [h1, h1', dite_false]
      simp only [hjeq, dite_true, Sum.elim_inr, id_eq]
  · have hj_ge : (frame (frame adv ++ List.ofFn x)).length ≤ j := by omega
    rw [List.getElem_append_right hj_ge]
    dsimp only [substitute, adviceGameWiring]
    have h1 : ¬j < 2 * ((frame adv).length + n) := by omega
    have h3 : j ≠ 2 * ((frame adv).length + n) := by omega
    simp only [h1, h3, dite_false, Sum.elim_inl, Fin.append_right, listToBitString_eq,
      List.getD_eq_getElem?_getD, List.getElem_take, List.getElem_drop]
    have hidx : j - (2 * ((frame adv).length + n) + 1) + 1 < w.length := by omega
    rw [List.getElem?_eq_getElem hidx, Option.getD_some]
    congr 1
    omega

private theorem two_pow_clog_le (m : ℕ) : 2 ^ Nat.clog 2 m ≤ 2 * m + 1 := by
  by_cases hm : m ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> simp
  · have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hpos : 0 < Nat.clog 2 m := by
      by_contra h0
      have hle := Nat.le_pow_clog Nat.one_lt_two m
      have : Nat.clog 2 m = 0 := by omega
      rw [this] at hle
      omega
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, pow_succ, mul_comm]
    omega

/-- **Lemma `lem:pspace-upper`** (`main.tex:470-493`): every language in `PSPACE/poly` has
`O(log n)` Debate Query Complexity. -/
theorem mem_logDQC_of_mem_pspacePoly {L : Language Bool}
    (hL : (L : Set (List Bool)) ∈ PSPACEPoly encBits) :
    L ∈ LogDQC := by
  obtain ⟨adv, hadv, B, hB, hLB⟩ := mem_PSPACEPoly.mp hL
  obtain ⟨p, V, hV_poly, hgame⟩ := exists_isGameVerifier_of_mem_PSPACE hB
  obtain ⟨LV, hLV_ppoly, hVLV⟩ := PPoly.exists_of_polyTime hV_poly
  let r : ℕ → ℕ := fun n => p.eval (2 * (adv n).length + 1 + n)
  let N : ℕ → ℕ := fun n => 2 * (2 * (adv n).length + 1 + n) + 1 + 2 * r n
  let Vn : ∀ n, BitString (n + 2 * (r n + 1)) → Bool := fun n z =>
    LV.slice (N n) (substitute (adviceGameWiring (adv n) n (r n)) z)
  have hVn_acc : ∀ (n : ℕ) (x : BitString n),
      L.slice n x = true ↔ VerifierAccepts (Vn n) x := by
    intro n x
    rw [Language.slice_eq_true_iff]
    have hmem : List.ofFn x ∈ L ↔ (adv n, List.ofFn x) ∈ B := by
      have h1 := hLB (List.ofFn x)
      rw [encBits_apply, List.length_ofFn] at h1
      exact h1
    rw [hmem, hgame (adv n, List.ofFn x)]
    have hlen_pair : (encPair encBits encBits (adv n, List.ofFn x)).length =
        2 * (adv n).length + 1 + n := by
      simp [encPair_apply, length_frame]
    rw [hlen_pair]
    change Alternation true (List.replicate (2 * r n) 1) _ ↔ _
    rw [alternation_true_iff_false_shift (r n), verifierAccepts_iff]
    refine alternation_congr_of_length fun w hw => ?_
    rw [sum_replicate_one] at hw
    rw [hVLV, encPair_apply, encPair_apply, encBits_apply, encBits_apply, encBits_apply]
    simp only [Vn]
    rw [Language.slice_eq_true_iff, ofFn_substitute_adviceGameWiring (adv n) x hw]
  have hdqc_le : ∀ n, dqc (L.slice n) ≤
      Nat.clog 2 (complexity interpretation (single (Vn n))) + 3 := by
    intro n
    obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity
      (I := interpretation) (f := single (Vn n))
    rw [← hsize]
    exact dqc_le_clog_size_add_three_of_verifier (hVn_acc n) c c.fanInAtMost_two hc
  have hN_poly : PolynomiallyBounded N := by
    have hinner : PolynomiallyBounded (fun n => 2 * (adv n).length + 1 + n) := by
      have h1 : PolynomiallyBounded (fun n => (adv n).length) := hadv
      fun_prop
    have hp_poly : PolynomiallyBounded (fun m => p.eval m) := by fun_prop
    have hr_poly : PolynomiallyBounded r := hp_poly.comp hinner
    have : PolynomiallyBounded (fun n => 2 * (2 * (adv n).length + 1 + n) + 1 + 2 * r n) := by
      fun_prop
    exact this
  have hS_poly : PolynomiallyBounded (fun n => complexity interpretation (single (Vn n))) := by
    have hLV_pb : PolynomiallyBounded (fun m => complexity interpretation (single (LV.slice m))) :=
      mem_PPoly.mp hLV_ppoly
    have hcomp : PolynomiallyBounded
        (fun n => complexity interpretation (single (LV.slice (N n))) + 2) := by
      have h1 := hLV_pb.comp hN_poly
      fun_prop
    exact hcomp.mono_of_le fun n => complexity_substitute_le (adviceGameWiring (adv n) n (r n)) _
  rw [mem_LogDQC_iff_polynomiallyBounded_two_pow]
  have hbound : PolynomiallyBounded
      (fun n => 8 * (2 * complexity interpretation (single (Vn n)) + 1)) := by
    fun_prop
  refine hbound.mono_of_le fun n => ?_
  calc 2 ^ dqc (L.slice n)
      ≤ 2 ^ (Nat.clog 2 (complexity interpretation (single (Vn n))) + 3) :=
        Nat.pow_le_pow_right Nat.two_pos (hdqc_le n)
    _ = 8 * 2 ^ Nat.clog 2 (complexity interpretation (single (Vn n))) := by
        rw [pow_add]; ring
    _ ≤ 8 * (2 * complexity interpretation (single (Vn n)) + 1) :=
        Nat.mul_le_mul_left 8 (two_pow_clog_le _)

/-! ### Lemma `lem:pspace-lower` (`LogDQC ⊆ PSPACE/poly`) -/

/-- Flat table entry representing one node of a decision tree:
`(isLeaf, leafVal, queryIdx, leftChild, rightChild)`. -/
private abbrev TreeNode : Type := Bool × Bool × ℕ × ℕ × ℕ

/-- Encoding of a `TreeNode` using unary natural indices. -/
private def encTreeNode : TreeNode ↪ List Bool :=
  encPair encBool (encPair encBool (encPair encUnary (encPair encUnary encUnary)))

/-- Total polynomial-time decoder for a `TreeNode`. -/
private def decTreeNode : Decoder encTreeNode :=
  Decoder.pair Decoder.bool
    (Decoder.pair Decoder.bool
      (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.unary)))

/-- Total polynomial-time decoder for a flat decision-tree table. -/
private def decTreeTable : Decoder (encList encTreeNode) :=
  Decoder.list decTreeNode

/-- Flatten a decision tree into a node array rooted at global index `base`. -/
private def flattenTree {m : ℕ} (base : ℕ) : DecisionTree (Fin m) Bool → List TreeNode
  | .leaf b => [(true, b, 0, 0, 0)]
  | .node i t₀ t₁ =>
      let left := flattenTree (base + 1) t₀
      let right := flattenTree (base + 1 + left.length) t₁
      (false, false, i.val, base + 1, base + 1 + left.length) :: (left ++ right)

private theorem length_flattenTree {m : ℕ} :
    ∀ (base : ℕ) (t : DecisionTree (Fin m) Bool),
      (flattenTree base t).length = t.nodeCount + t.leafCount
  | _, .leaf _ => rfl
  | base, .node _ t₀ t₁ => by
      simp only [flattenTree, List.length_cons, List.length_append,
        length_flattenTree, DecisionTree.nodeCount_node, DecisionTree.leafCount]
      omega

private theorem length_flattenTree_pos {m : ℕ} (base : ℕ) (t : DecisionTree (Fin m) Bool) :
    0 < (flattenTree base t).length := by
  rw [length_flattenTree]
  have := t.leafCount_eq_nodeCount_add_one
  omega

private theorem depth_le_nodeCount {ι β : Type*} :
    ∀ (t : DecisionTree ι β), t.depth ≤ t.nodeCount
  | .leaf _ => le_rfl
  | .node _ t₀ t₁ => by
      simp only [DecisionTree.depth_node, DecisionTree.nodeCount_node]
      have h0 := depth_le_nodeCount t₀
      have h1 := depth_le_nodeCount t₁
      omega

private theorem flattenTree_bounds {m : ℕ} :
    ∀ (base : ℕ) (t : DecisionTree (Fin m) Bool) (e : TreeNode),
      e ∈ flattenTree base t →
        e.2.2.1 ≤ m ∧
        e.2.2.2.1 ≤ base + (flattenTree base t).length ∧
        e.2.2.2.2 ≤ base + (flattenTree base t).length
  | base, .leaf b, e, he => by
      simp only [flattenTree, List.mem_singleton] at he
      subst he
      simp
  | base, .node i t₀ t₁, e, he => by
      simp only [flattenTree, List.mem_cons, List.mem_append, List.length_cons,
        List.length_append] at he ⊢
      rcases he with rfl | h0 | h1
      · refine ⟨i.isLt.le, by dsimp only; omega, by dsimp only; omega⟩
      · obtain ⟨hq, hl, hr⟩ := flattenTree_bounds (base + 1) t₀ e h0
        exact ⟨hq, by omega, by omega⟩
      · obtain ⟨hq, hl, hr⟩ :=
          flattenTree_bounds (base + 1 + (flattenTree (base + 1) t₀).length) t₁ e h1
        exact ⟨hq, by omega, by omega⟩

private theorem length_encTreeNode_le (e : TreeNode) {Q L : ℕ}
    (hq : e.2.2.1 ≤ Q) (hl : e.2.2.2.1 ≤ L) (hr : e.2.2.2.2 ≤ L) :
    (encTreeNode e).length ≤ 2 * Q + 4 * L + 16 := by
  rcases e with ⟨b1, b2, q, l, r⟩
  simp only [encTreeNode, length_encPair, encBool_apply, List.length_singleton,
    encUnary_apply, List.length_replicate] at hq hl hr ⊢
  omega

private theorem length_encList_treeNode_le (table : List TreeNode) {B : ℕ}
    (hB : ∀ e ∈ table, (encTreeNode e).length ≤ B) :
    (encList encTreeNode table).length ≤ table.length * (2 * B + 1) := by
  induction table with
  | nil => simp
  | cons e rest ih =>
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      have he := hB e (List.mem_cons_self ..)
      have hrest := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
      nlinarith

/-- One step of evaluating a flat decision-tree table, clamping child pointers to `table.length`
so the unary state stays bounded on arbitrary (possibly malformed) tables. -/
private def treeStep (p : List TreeNode × List Bool) (cur : ℕ) : ℕ :=
  let e := p.1.getD cur (true, false, 0, 0, 0)
  if e.1 then cur
  else min (if p.2.getD e.2.2.1 false then e.2.2.2.2 else e.2.2.2.1) p.1.length

private theorem treeStep_le (p : List TreeNode × List Bool) {cur : ℕ} (hcur : cur ≤ p.1.length) :
    treeStep p cur ≤ p.1.length := by
  unfold treeStep
  dsimp only
  split_ifs
  · exact hcur
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_right _ _

private theorem iterate_treeStep_le (p : List TreeNode × List Bool) :
    ∀ i : ℕ, (treeStep p)^[i] 0 ≤ p.1.length
  | 0 => Nat.zero_le _
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      exact treeStep_le p (iterate_treeStep_le p i)

private theorem iterate_treeStep_flattenTree {m : ℕ} (table : List TreeNode) (bits : List Bool)
    (z : BitString m) (hbits : ∀ i : Fin m, bits.getD i.val false = z i) :
    ∀ (t : DecisionTree (Fin m) Bool) (base : ℕ)
      (_hbound : base + (flattenTree base t).length ≤ table.length)
      (_hslice : ∀ j (hj : j < (flattenTree base t).length),
        table[base + j]? = some (flattenTree base t)[j])
      (steps : ℕ) (_hsteps : t.depth ≤ steps),
      (table.getD ((treeStep (table, bits))^[steps] base) (true, false, 0, 0, 0)).1 = true ∧
      (table.getD ((treeStep (table, bits))^[steps] base) (true, false, 0, 0, 0)).2.1 = t.eval z
  | .leaf b, base, hbound, hslice, steps, _ => by
      have h0 : table[base]? = some (true, b, 0, 0, 0) := by
        simpa [flattenTree] using hslice 0 (by simp [flattenTree])
      have hget : table.getD base (true, false, 0, 0, 0) = (true, b, 0, 0, 0) := by
        rw [List.getD_eq_getElem?_getD, h0]; rfl
      have hfix : ∀ s : ℕ, (treeStep (table, bits))^[s] base = base := by
        intro s
        induction s with
        | zero => rfl
        | succ s ih =>
            rw [Function.iterate_succ_apply', ih, treeStep]
            dsimp only
            rw [hget]
            rfl
      rw [hfix steps, hget]
      exact ⟨rfl, rfl⟩
  | .node i t₀ t₁, base, hbound, hslice, steps, hsteps => by
      rcases steps with _ | steps
      · simp only [DecisionTree.depth_node] at hsteps; omega
      · rw [Function.iterate_succ_apply]
        let left := flattenTree (base + 1) t₀
        let right := flattenTree (base + 1 + left.length) t₁
        have hlen_full : (flattenTree base (.node i t₀ t₁)).length =
            1 + left.length + right.length := by
          simp [flattenTree, left, right]; omega
        have hroot : table[base]? =
            some (false, false, i.val, base + 1, base + 1 + left.length) := by
          simpa [flattenTree, left, right] using hslice 0 (by simp [flattenTree])
        have hget : table.getD base (true, false, 0, 0, 0) =
            (false, false, i.val, base + 1, base + 1 + left.length) := by
          rw [List.getD_eq_getElem?_getD, hroot]; rfl
        have hstep_val : treeStep (table, bits) base =
            if z i then base + 1 + left.length else base + 1 := by
          unfold treeStep
          dsimp only
          rw [hget]
          simp only [Bool.false_eq_true, ↓reduceIte, hbits i]
          cases z i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact Nat.min_eq_left (by omega)
          · simp only [↓reduceIte]
            exact Nat.min_eq_left (by omega)
        rw [hstep_val]
        simp only [DecisionTree.depth_node] at hsteps
        simp only [DecisionTree.eval_node]
        cases hzi : z i
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
          refine iterate_treeStep_flattenTree table bits z hbits t₀ (base + 1)
            (by dsimp only [left, right] at hlen_full ⊢; omega) (fun j hj => ?_) steps (by omega)
          have hidx : table[base + (j + 1)]? =
              some (flattenTree base (.node i t₀ t₁))[j + 1] :=
            hslice (j + 1) (by dsimp only [left, right] at hlen_full ⊢; omega)
          have h1 : base + 1 + j = base + (j + 1) := by omega
          rw [h1, hidx]
          congr 1
          simp only [flattenTree, List.getElem_cons_succ]
          exact List.getElem_append_left hj
        · simp only [↓reduceIte, Bool.cond_true]
          refine iterate_treeStep_flattenTree table bits z hbits t₁ (base + 1 + left.length)
            (by dsimp only [left, right] at hlen_full ⊢; omega) (fun j hj => ?_) steps (by omega)
          have hidx : table[base + (1 + left.length + j)]? =
              some (flattenTree base (.node i t₀ t₁))[1 + left.length + j] :=
            hslice (1 + left.length + j) (by dsimp only [left, right] at hlen_full hj ⊢; omega)
          have h1 : base + 1 + left.length + j = base + (1 + left.length + j) := by omega
          rw [h1, hidx]
          congr 1
          have h2 : 1 + left.length + j = (left.length + j) + 1 := by omega
          simp only [flattenTree, h2, List.getElem_cons_succ]
          rw [List.getElem_append_right (by dsimp only [left]; omega)]
          simp [left]

/-- Polynomial-time verifier evaluating a flat decision-tree advice table `u` on `x ++ w.drop 1`. -/
private def flatTreeVerifier (y : (List Bool × List Bool) × List Bool) : Bool :=
  let table := decTreeTable.decode y.1.1
  let bits := y.1.2 ++ y.2.drop 1
  let finalIdx := (treeStep (table, bits))^[table.length] 0
  (table.getD finalIdx (true, false, 0, 0, 0)).2.1

private theorem flatTreeVerifier_flattenTree {n k : ℕ} (t : DecisionTree (Fin (n + 2 * k)) Bool)
    (x : BitString n) (w : List Bool) :
    flatTreeVerifier ((encList encTreeNode (flattenTree 0 t), List.ofFn x), w) =
      t.eval (Fin.append x (listToBitString (2 * k) (w.drop 1))) := by
  simp only [flatTreeVerifier, decTreeTable.decode_enc]
  let table := flattenTree 0 t
  have hbits : ∀ i : Fin (n + 2 * k),
      (List.ofFn x ++ w.drop 1).getD i.val false =
        Fin.append x (listToBitString (2 * k) (w.drop 1)) i := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Fin.append_left, Fin.val_castAdd, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp)]
      simp
    · simp only [Fin.append_right, Fin.val_natAdd, listToBitString_eq,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp)]
      simp
  have hdepth : t.depth ≤ table.length := by
    have h1 := depth_le_nodeCount t
    have h2 := length_flattenTree 0 t
    dsimp only [table]
    omega
  exact (iterate_treeStep_flattenTree table (List.ofFn x ++ w.drop 1) _ hbits t 0
    (by simp [table]) (fun j hj => by simp [table, hj])
    table.length hdepth).2

private theorem computableInPolyTime_treeStep :
    ComputableInPolyTime (fun q : (List TreeNode × List Bool) × ℕ => treeStep q.1 q.2)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encUnary := by
  unfold treeStep
  have htab : ComputableInPolyTime (fun q : (List TreeNode × List Bool) × ℕ => q.1.1)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) (encList encTreeNode) := by
    fun_prop
  have hbits : ComputableInPolyTime (fun q : (List TreeNode × List Bool) × ℕ => q.1.2)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encBits := by
    fun_prop
  have hcur : ComputableInPolyTime (fun q : (List TreeNode × List Bool) × ℕ => q.2)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encUnary := by
    fun_prop
  have hnode : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ => q.1.1.getD q.2 (true, false, 0, 0, 0))
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encTreeNode :=
    ComputableInPolyTime.listGetDWithInput htab hcur (true, false, 0, 0, 0)
  have hisLeaf : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ => (q.1.1.getD q.2 (true, false, 0, 0, 0)).1)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encBool :=
    (ComputableInPolyTime.fst encBool _).comp hnode
  have hrest1 : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ => (q.1.1.getD q.2 (true, false, 0, 0, 0)).2)
      (encPair (encPair (encList encTreeNode) encBits) encUnary)
      (encPair encBool (encPair encUnary (encPair encUnary encUnary))) :=
    (ComputableInPolyTime.snd encBool _).comp hnode
  have hrest2 : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ => (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2)
      (encPair (encPair (encList encTreeNode) encBits) encUnary)
      (encPair encUnary (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd encBool _).comp hrest1
  have hqIdx : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ => (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.1)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp hrest2
  have hchildren : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ => (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.2)
      (encPair (encPair (encList encTreeNode) encBits) encUnary)
      (encPair encUnary encUnary) :=
    (ComputableInPolyTime.snd encUnary _).comp hrest2
  have hleft : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ => (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.2.1)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hchildren
  have hright : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ => (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.2.2)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hchildren
  have hbit : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ =>
        q.1.2.getD (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.1 false)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hbits hqIdx false
  have hlen : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ => q.1.1.length)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encUnary :=
    (ComputableInPolyTime.length_list encTreeNode).comp htab
  have hnext : ComputableInPolyTime
      (fun q : (List TreeNode × List Bool) × ℕ =>
        min (if q.1.2.getD (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.1 false
            then (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.2.2
            else (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.2.1) q.1.1.length)
      (encPair (encPair (encList encTreeNode) encBits) encUnary) encUnary := by
    have hch : ComputableInPolyTime
        (fun q : (List TreeNode × List Bool) × ℕ =>
          if q.1.2.getD (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.1 false
          then (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.2.2
          else (q.1.1.getD q.2 (true, false, 0, 0, 0)).2.2.2.1)
        (encPair (encPair (encList encTreeNode) encBits) encUnary) encUnary :=
      ComputableInPolyTime.ite hbit hright hleft
    fun_prop
  exact ComputableInPolyTime.ite hisLeaf hcur hnext

private theorem computableInPolyTime_flatTreeVerifier :
    ComputableInPolyTime flatTreeVerifier
      (encPair (encPair encBits encBits) encBits) encBool := by
  let encIn := encPair (encPair encBits encBits) encBits
  have htab : ComputableInPolyTime
      (fun y : (List Bool × List Bool) × List Bool => decTreeTable.decode y.1.1)
      encIn (encList encTreeNode) := by
    have hu : ComputableInPolyTime (fun y : (List Bool × List Bool) × List Bool => y.1.1)
        encIn encBits := by fun_prop
    exact decTreeTable.computableInPolyTime.comp hu
  have hbits : ComputableInPolyTime
      (fun y : (List Bool × List Bool) × List Bool => y.1.2 ++ y.2.drop 1)
      encIn encBits := by
    have hx : ComputableInPolyTime (fun y : (List Bool × List Bool) × List Bool => y.1.2)
        encIn encBits := by fun_prop
    have hw : ComputableInPolyTime (fun y : (List Bool × List Bool) × List Bool => y.2)
        encIn encBits := by fun_prop
    have hdrop : ComputableInPolyTime (fun y : (List Bool × List Bool) × List Bool => y.2.drop 1)
        encIn encBits :=
      ComputableInPolyTime.bitsDropWithInput hw (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.bitsAppend hx hdrop
  have hpar : ComputableInPolyTime
      (fun y : (List Bool × List Bool) × List Bool =>
        (decTreeTable.decode y.1.1, y.1.2 ++ y.2.drop 1))
      encIn (encPair (encList encTreeNode) encBits) :=
    htab.prod hbits
  have hcnt : ComputableInPolyTime
      (fun y : (List Bool × List Bool) × List Bool => (decTreeTable.decode y.1.1).length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encTreeNode).comp htab
  have hloop : ComputableInPolyTime
      (fun y : (List Bool × List Bool) × List Bool =>
        (treeStep (decTreeTable.decode y.1.1, y.1.2 ++ y.2.drop 1))^[
          (decTreeTable.decode y.1.1).length] 0)
      encIn encUnary :=
    ComputableInPolyTime.iterateWith hpar hcnt (ComputableInPolyTime.const 0)
      computableInPolyTime_treeStep hcnt.polyBounded fun y i _ => by
        simpa only [encUnary_apply, List.length_replicate] using
          iterate_treeStep_le (decTreeTable.decode y.1.1, y.1.2 ++ y.2.drop 1) i
  have hnode : ComputableInPolyTime
      (fun y : (List Bool × List Bool) × List Bool =>
        (decTreeTable.decode y.1.1).getD
          ((treeStep (decTreeTable.decode y.1.1, y.1.2 ++ y.2.drop 1))^[
            (decTreeTable.decode y.1.1).length] 0) (true, false, 0, 0, 0))
      encIn encTreeNode :=
    ComputableInPolyTime.listGetDWithInput htab hloop (true, false, 0, 0, 0)
  have hrest : ComputableInPolyTime
      (fun y : (List Bool × List Bool) × List Bool =>
        ((decTreeTable.decode y.1.1).getD
          ((treeStep (decTreeTable.decode y.1.1, y.1.2 ++ y.2.drop 1))^[
            (decTreeTable.decode y.1.1).length] 0) (true, false, 0, 0, 0)).2)
      encIn (encPair encBool (encPair encUnary (encPair encUnary encUnary))) :=
    (ComputableInPolyTime.snd encBool _).comp hnode
  exact (ComputableInPolyTime.fst encBool _).comp hrest

/-- **Lemma `lem:pspace-lower`** (`main.tex:495-510`): every language whose slices have `O(log n)`
Debate Query Complexity belongs to `PSPACE/poly`. -/
theorem mem_pspacePoly_of_mem_logDQC {L : Language Bool} (hL : L ∈ LogDQC) :
    (L : Set (List Bool)) ∈ PSPACEPoly encBits := by
  have hpow : PolynomiallyBounded (fun n => 2 ^ dqc (L.slice n)) :=
    mem_LogDQC_iff_polynomiallyBounded_two_pow.mp hL
  obtain ⟨C₀, D₀, hCD⟩ := polynomiallyBounded_iff_le.mp hpow
  -- For each length `n`, choose a compressed valid `(k n, dqc (L.slice n))`-debate with
  -- `k n ≤ 2 ^ dqc (L.slice n)`.
  have hex : ∀ n : ℕ, ∃ k : ℕ, k ≤ 2 ^ dqc (L.slice n) ∧
      IsValidDebate (L.slice n) k (dqc (L.slice n)) := by
    intro n
    obtain ⟨k₀, hk₀⟩ := exists_validDebate_depth_eq_dqc (L.slice n)
    exact exists_validDebate_rounds_le_two_pow hk₀
  choose k hk_le hvalid using hex
  choose D hD_depth using fun n => isValidDebate_iff.mp (hvalid n)
  let adv : ℕ → List Bool := fun n => encList encTreeNode (flattenTree 0 (D n).verifier)
  have hadv_poly : PolynomiallyBounded (fun n => (adv n).length) := by
    have hlen_le : ∀ n : ℕ,
        (adv n).length ≤
          (2 * 2 ^ dqc (L.slice n)) *
            (2 * (2 * (n + 2 * 2 ^ dqc (L.slice n)) + 4 * (2 * 2 ^ dqc (L.slice n)) + 16) + 1) := by
      intro n
      let t := (D n).verifier
      let tab := flattenTree 0 t
      have htab_len : tab.length ≤ 2 * 2 ^ dqc (L.slice n) := by
        have h1 := length_flattenTree 0 t
        have h2 := t.leafCount_eq_nodeCount_add_one
        have h3 := t.leafCount_le_two_pow_depth
        have h4 : 2 ^ t.depth ≤ 2 ^ dqc (L.slice n) :=
          Nat.pow_le_pow_right Nat.two_pos (hD_depth n)
        dsimp only [tab]
        omega
      have he_le : ∀ e ∈ tab,
          (encTreeNode e).length ≤
            2 * (n + 2 * 2 ^ dqc (L.slice n)) + 4 * (2 * 2 ^ dqc (L.slice n)) + 16 := by
        intro e he
        obtain ⟨hq, hl, hr⟩ := flattenTree_bounds 0 t e he
        dsimp only [tab] at htab_len
        exact length_encTreeNode_le e (by have := hk_le n; omega) (by omega) (by omega)
      exact (length_encList_treeNode_le tab he_le).trans
        (Nat.mul_le_mul_right _ htab_len)
    have hupper : PolynomiallyBounded (fun n =>
        (2 * 2 ^ dqc (L.slice n)) *
          (2 * (2 * (n + 2 * 2 ^ dqc (L.slice n)) + 4 * (2 * 2 ^ dqc (L.slice n)) + 16) + 1)) := by
      fun_prop
    exact hupper.mono_of_le hlen_le
  let q : Polynomial ℕ := Polynomial.C C₀ * (Polynomial.X + 1) ^ D₀ + 1
  let B : Set (List Bool × List Bool) :=
    {a | Alternation true (List.replicate (2 * q.eval (encPair encBits encBits a).length) 1)
      fun w => flatTreeVerifier (a, w) = true}
  have hB : B ∈ PSPACE (encPair encBits encBits) := by
    rw [mem_PSPACE_iff_exists_isGameVerifier]
    exact ⟨q, flatTreeVerifier, computableInPolyTime_flatTreeVerifier, fun _ => Iff.rfl⟩
  refine mem_PSPACEPoly.mpr ⟨adv, hadv_poly, B, hB, fun x => ?_⟩
  simp only [encBits_apply, B, Set.mem_ofPred_eq]
  set n := x.length
  let x' : BitString n := fun i => x[i.val]
  have hx_eq : List.ofFn x' = x := by
    apply List.ext_getElem (by simp [n])
    intro i hi _
    simp [x']
  have hmem_slice : x ∈ (L : Set (List Bool)) ↔ L.slice n x' = true := by
    have h1 : List.ofFn x' ∈ L ↔ L.slice n x' = true := Language.slice_eq_true_iff.symm
    rw [hx_eq] at h1
    exact h1
  refine hmem_slice.trans ?_
  rw [(nonempty_validDebateSystem_iff (D n).verifier).mp ⟨D n, rfl⟩ x', verifierAccepts_iff]
  have hlen_ge : n ≤ (encPair encBits encBits (adv n, x)).length := by
    simp [encPair_apply, n]
  have hM : k n + 1 ≤ q.eval (encPair encBits encBits (adv n, x)).length := by
    have hq_mono : q.eval n ≤ q.eval (encPair encBits encBits (adv n, x)).length := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      gcongr
    have hqn : k n + 1 ≤ q.eval n := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have h1 := hk_le n
      have h2 := hCD n
      omega
    exact hqn.trans hq_mono
  rw [alternation_false_iff_true_shift hM]
  refine alternation_congr_of_length fun w hw => ?_
  rw [sum_replicate_one] at hw
  have hv : flatTreeVerifier ((adv n, x), w) =
      (D n).verifier.eval (Fin.append x' (listToBitString (2 * k n) (w.drop 1))) := by
    conv_lhs => rw [← hx_eq]
    exact flatTreeVerifier_flattenTree (D n).verifier x' w
  rw [hv]
  have htake : listToBitString (2 * k n) ((w.drop 1).take (2 * k n)) =
      listToBitString (2 * k n) (w.drop 1) := by
    funext i
    simp only [listToBitString_eq, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt i.isLt]
  rw [htake]

/-! ### Theorem `thm:pspace-characterisation` (`PSPACE/poly = LogDQC`) -/

/-- **Theorem `thm:pspace-characterisation` and Introduction Theorem**
(`main.tex:119-121, 459-461`): a Boolean language lies in `PSPACE/poly` if and only if its
slices have `O(log n)` Debate Query Complexity. -/
theorem mem_pspacePoly_iff_mem_logDQC (L : Language Bool) :
    (L : Set (List Bool)) ∈ PSPACEPoly encBits ↔ L ∈ LogDQC :=
  ⟨mem_logDQC_of_mem_pspacePoly, mem_pspacePoly_of_mem_logDQC⟩

/-- Set-equality form of **Theorem `thm:pspace-characterisation`** (`main.tex:120, 460`):
`PSPACE/poly = {L : DQC(L) = O(log n)}`. -/
theorem pspacePoly_eq_logDQC : PSPACEPoly encBits = (LogDQC : Set (Set (List Bool))) :=
  Set.ext fun L => mem_pspacePoly_iff_mem_logDQC L

/-! ### Non-vacuity witness for `PSPACE/poly = LogDQC` -/

private theorem foldl_xor_update {n : ℕ} (x : BitString n) (i : Fin n) (init : Bool) :
    (List.ofFn (Function.update x i (!x i))).foldl xor init =
      !((List.ofFn x).foldl xor init) := by
  induction n generalizing init with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [List.ofFn_succ, List.foldl_cons, Function.update_self]
        have htail : (fun k : Fin n => Function.update x 0 (!x 0) k.succ) =
            (fun k : Fin n => x k.succ) := by
          funext k; exact Function.update_of_ne (Fin.succ_ne_zero k) _ _
        rw [htail]
        have hflip : ∀ (l : List Bool) (b : Bool), l.foldl xor (!b) = !(l.foldl xor b) := by
          intro l
          induction l with
          | nil => intro b; rfl
          | cons a t iht =>
              intro b
              simp only [List.foldl_cons]
              rw [show (!b ^^ a) = !(b ^^ a) by cases a <;> cases b <;> rfl]
              exact iht (b ^^ a)
        rw [show (init ^^ !x 0) = !(init ^^ x 0) by cases init <;> cases x 0 <;> rfl]
        exact hflip _ _
      · simp only [List.ofFn_succ, List.foldl_cons]
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        have htail : (fun k : Fin n => Function.update x j.succ (!x j.succ) k.succ) =
            Function.update (fun k : Fin n => x k.succ) j (!(x j.succ)) := by
          funext k
          by_cases hk : k = j
          · subst hk; simp
          · rw [Function.update_of_ne hk, Function.update_of_ne (by simpa [Fin.ext_iff] using hk)]
        rw [htail]
        exact ih (fun k => x k.succ) j (init ^^ x 0)

private theorem synth_parity_prefix {n : ℕ} : ∀ (m : ℕ) (hm : m ≤ n),
    Synthesis interpretation (inputs n)
      {fun x =>
        (List.ofFn fun j : Fin m => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).foldl xor false}
      (4 * m + 1)
  | 0, _ => by
      simpa using (Synthesis.const (n := n) false).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  | m + 1, hm => by
      have ih := synth_parity_prefix m (Nat.le_of_succ_le hm)
      let prev : BooleanFunction n := fun x =>
        (List.ofFn fun j : Fin m =>
          x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩).foldl xor false
      let bit : BooleanFunction n := fun x => x ⟨m, hm⟩
      have hbit : bit ∈ inputs n := ⟨⟨m, hm⟩, rfl⟩
      have hstep : Synthesis interpretation (inputs n ∪ {prev}) {fun x => prev x ^^ bit x} 4 := by
        have h_and : Synthesis interpretation (inputs n ∪ {prev}) {fun x => prev x && bit x} 1 :=
          (Synthesis.of_mem (by simp)).and (Synthesis.of_mem (Set.mem_union_left _ hbit))
        have h_or : Synthesis interpretation (inputs n ∪ {prev}) {fun x => prev x || bit x} 1 :=
          (Synthesis.of_mem (by simp)).or (Synthesis.of_mem (Set.mem_union_left _ hbit))
        have h_not : Synthesis interpretation (inputs n ∪ {prev})
            {fun x => !(prev x && bit x)} 2 := h_and.not
        have h_xor : Synthesis interpretation (inputs n ∪ {prev})
            {fun x => (prev x || bit x) && !(prev x && bit x)} 4 :=
          h_or.and h_not
        refine Synthesis.congr_iff h_xor fun x => ?_
        cases prev x <;> cases bit x <;> rfl
      have heq : (fun x => prev x ^^ bit x) =
          (fun x => (List.ofFn fun j : Fin (m + 1) =>
            x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩).foldl xor false) := by
        funext x
        rw [List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
        rfl
      rw [heq] at hstep
      exact (ih.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Unconditional non-degenerate language witness for **Theorem `thm:pspace-characterisation`**:
the parity language depends on all `n` input bits at every input length `n` and belongs to both
`PSPACEPoly encBits` and `LogDQC`. -/
theorem parityLang_nonvacuity_witness :
    ∃ L : Language Bool,
      (∀ n, DependsOnAll (L.slice n)) ∧
      (L : Set (List Bool)) ∈ PSPACEPoly encBits ∧
      L ∈ LogDQC := by
  let L : Language Bool := {w | w.foldl xor false = true}
  have hslice : ∀ n (x : BitString n), L.slice n x = (List.ofFn x).foldl xor false := fun n x => by
    rw [Bool.eq_iff_iff]
    exact Language.slice_eq_true_iff
  have hdep : ∀ n, DependsOnAll (L.slice n) := fun n =>
    dependsOnAll_iff.mpr fun i => dependsOnCoord_iff.mpr <| by
      refine ⟨fun _ => false, ?_⟩
      rw [hslice, hslice, foldl_xor_update]
      simp
  have hlogDQC : L ∈ LogDQC := by
    rw [mem_LogDQC_iff_polynomiallyBounded_two_pow]
    refine PolynomiallyBounded.mono_of_le (g := fun n => 16 * (4 * n + 1)) (by fun_prop) fun n => ?_
    obtain ⟨c, hc, hc_size⟩ := (synth_parity_prefix (n := n) n le_rfl).exists_circuit
    have hc' : c.Computes interpretation (single (L.slice n)) := by
      intro x
      have h1 := hc x
      funext j
      fin_cases j
      simpa [single_apply, hslice] using congrFun h1 0
    have hdqc := dqc_le_clog_size_add_three c hc'
    have hpow : 2 ^ dqc (L.slice n) ≤ 2 ^ (Nat.clog 2 c.size + 3) :=
      Nat.pow_le_pow_right Nat.two_pos hdqc
    have hclog_le : 2 ^ Nat.clog 2 c.size ≤ 2 * (4 * n + 1) := by
      by_cases hc1 : c.size ≤ 1
      · have h0 : Nat.clog 2 c.size = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h | h <;> simp [h]
        rw [h0]
        omega
      · have hgt1 : 1 < c.size := by omega
        have hpos : 0 < Nat.clog 2 c.size := by
          by_contra h0
          have hle := Nat.le_pow_clog Nat.one_lt_two c.size
          have : Nat.clog 2 c.size = 0 := by omega
          rw [this] at hle
          omega
        have hpred := Nat.pow_pred_clog_lt_self 2 hgt1
        rw [Nat.pred_eq_sub_one] at hpred
        have h2 : 2 ^ Nat.clog 2 c.size = 2 * 2 ^ (Nat.clog 2 c.size - 1) := by
          conv_lhs => rw [show Nat.clog 2 c.size = (Nat.clog 2 c.size - 1) + 1 by omega,
            pow_succ, mul_comm]
        omega
    calc 2 ^ dqc (L.slice n)
        ≤ 2 ^ (Nat.clog 2 c.size + 3) := hpow
      _ = 8 * 2 ^ Nat.clog 2 c.size := by rw [pow_add]; ring
      _ ≤ 8 * (2 * (4 * n + 1)) := Nat.mul_le_mul_left 8 hclog_le
      _ = 16 * (4 * n + 1) := by ring
  exact ⟨L, hdep, mem_pspacePoly_of_mem_logDQC hlogDQC, hlogDQC⟩

end Papers.arxiv_2602_08630

end
