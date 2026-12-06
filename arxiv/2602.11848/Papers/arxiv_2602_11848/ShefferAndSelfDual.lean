module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pelle Brooke Borgeke,
   "PBNF-transform as a formulation of Propositional Calculus, II",
   arXiv:2602.11848 (v1), https://arxiv.org/abs/2602.11848v1.
   Original paper copyright (c) 2026 Pelle Brooke Borgeke, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Papers.arxiv_2602_11848.Generators

/-!
# Sheffer Connectives, Diagonal Negation, and Self-Dual Implication Pairs (`arXiv:2602.11848v1`, §3)

Formalizes Section 3, Theorem 3.2 through Remark 3.8 (`document.tex`,
lines 205–212) of Pelle Brooke Borgeke, *PBNF-transform as a formulation of Propositional Calculus,
II* (`arXiv:2602.11848v1`): singleton functional completeness of `boolNandOp` (`↑`) and
`boolNorOp` (`↓`), classification of binary operators satisfying `f ![p, p] = p + 1`, the diagonal
polynomial equation `p ↑ q = p ↓ q ↔ p = q` and constant evaluations at `(0, 0)` and `(1, 1)`
(including `0 ⇎ 0 = 0 ≠ 1`), arity separation (`4 ≠ 16`) and unary-to-binary PBNF embedding
`embedUnaryPolyToBinary` unifying the five representations of negation over `{0, p, p + 1, 1}`,
completeness of `{⇒, ⇍}` vs. non-completeness of the affine pair `{⇔, ⇎}`, and Church's `⊕`-shift.

## Main declarations

- `Papers.arxiv_2602_11848.forall_binary_cloneGen_singleton_iff`,
  `Papers.arxiv_2602_11848.diag_eq_add_one_iff_mem`,
  `Papers.arxiv_2602_11848.boolNandOp_eq_boolNorOp_iff`,
  `Papers.arxiv_2602_11848.boolNandOp_zero_zero`,
  `Papers.arxiv_2602_11848.boolNorOp_zero_zero`,
  `Papers.arxiv_2602_11848.boolNandOp_one_one`,
  `Papers.arxiv_2602_11848.boolNorOp_one_one`,
  `Papers.arxiv_2602_11848.boolXorOp_zero_zero`,
  `Papers.arxiv_2602_11848.boolXorOp_zero_zero_ne_one`: singleton Sheffer/Peirce generation,
  diagonal equation, and constant evaluations.
- `Papers.arxiv_2602_11848.card_unaryOps_fin_one`,
  `Papers.arxiv_2602_11848.card_unaryOps_ne_card_binaryBoolOps`,
  `Papers.arxiv_2602_11848.card_venn_regions_unary_ne_binary`,
  `Papers.arxiv_2602_11848.cbnf_true_regions_boolNotOp_vs_nand`,
  `Papers.arxiv_2602_11848.leibniz_weight_separation_boolNotOp_nandDiag`,
  `Papers.arxiv_2602_11848.liftUnaryOpToBinary`,
  `Papers.arxiv_2602_11848.embedUnaryPolyToBinary`,
  `Papers.arxiv_2602_11848.embedUnaryPolyToBinary_anfPoly`,
  `Papers.arxiv_2602_11848.pbnfNormal_nand_diag_eq_embedUnary_boolNotOp`,
  `Papers.arxiv_2602_11848.proposition_3_6`,
  `Papers.arxiv_2602_11848.range_embedUnary_anfPoly`,
  `Papers.arxiv_2602_11848.remark_3_4_symbol_set_typo_ne`: arity and Venn-region separation,
  unary-to-binary PBNF embedding, decidable polynomial equality (Theorem 3.5), and binary
  representations of negation (Proposition 3.6).
- `Papers.arxiv_2602_11848.forall_binary_cloneGen_imp_convNimp`,
  `Papers.arxiv_2602_11848.not_forall_binary_cloneGen_iff_xor`,
  `Papers.arxiv_2602_11848.projPOp_notMem_subring_closure_iff_xor`,
  `Papers.arxiv_2602_11848.boolOutputCompl_boolImpOp_add_boolXorOp`: self-dual implication vs.
  biconditional/XOR pairs and Church's `⊕`-shift.
-/

public section

namespace Papers.arxiv_2602_11848

open BooleanFunction

/-! ### Local ZMod 2 and Binary Truth-Table Helpers -/

section LocalHelpers

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma fin_two_vec_eta (x : Fin 2 → ZMod 2) : x = ![x 0, x 1] := by
  ext i; fin_cases i <;> rfl
private lemma fin_one_vec_eta (x : Fin 1 → ZMod 2) : x = ![x 0] := by
  ext i; fin_cases i; rfl
private lemma binaryBoolOp_ext {f g : (Fin 2 → ZMod 2) → ZMod 2}
    (h11 : f ![1, 1] = g ![1, 1]) (h10 : f ![1, 0] = g ![1, 0])
    (h01 : f ![0, 1] = g ![0, 1]) (h00 : f ![0, 0] = g ![0, 0]) : f = g := by
  ext x; rw [fin_two_vec_eta x]
  rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;> simp only [hx0, hx1, h11, h10, h01, h00]
private lemma op_ext {f g : (Fin 2 → ZMod 2) → ZMod 2}
    (h : f ![1, 1] = g ![1, 1] ∧ f ![1, 0] = g ![1, 0] ∧
      f ![0, 1] = g ![0, 1] ∧ f ![0, 0] = g ![0, 0] := by decide) : f = g :=
  binaryBoolOp_ext h.1 h.2.1 h.2.2.1 h.2.2.2
private lemma eq_op_of_vals {f : (Fin 2 → ZMod 2) → ZMod 2} (g : (Fin 2 → ZMod 2) → ZMod 2)
    {a b c d : ZMod 2} (h1 : f ![1, 1] = a) (h2 : f ![1, 0] = b)
    (h3 : f ![0, 1] = c) (h4 : f ![0, 0] = d)
    (hg : g ![1, 1] = a ∧ g ![1, 0] = b ∧ g ![0, 1] = c ∧ g ![0, 0] = d := by decide) : f = g :=
  binaryBoolOp_ext (h1.trans hg.1.symm) (h2.trans hg.2.1.symm)
    (h3.trans hg.2.2.1.symm) (h4.trans hg.2.2.2.symm)
private lemma mvPoly_one_add_one : (1 : MvPolynomial (Fin 2) (ZMod 2)) + 1 = 0 := by
  rw [← map_one MvPolynomial.C, ← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
@[simp] private lemma mvPoly_add_self (P : MvPolynomial (Fin 2) (ZMod 2)) : P + P = 0 := by
  have h : P + P = MvPolynomial.C (1 + 1 : ZMod 2) * P := by
    rw [map_add, map_one, add_mul, one_mul]
  rw [h, show (1 : ZMod 2) + 1 = 0 by decide, map_zero, zero_mul]
private lemma univ_fin_two_zmod2 :
    (Finset.univ : Finset (Fin 2 → ZMod 2)) = {![1, 1], ![1, 0], ![0, 1], ![0, 0]} := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rw [fin_two_vec_eta x]
  rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;> simp [hx0, hx1]
private lemma card_filter_eq_one_fin_two (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (Finset.univ.filter fun x ↦ f x = 1).card =
      (if f ![1, 1] = 1 then 1 else 0) + (if f ![1, 0] = 1 then 1 else 0) +
        (if f ![0, 1] = 1 then 1 else 0) + (if f ![0, 0] = 1 then 1 else 0) := by
  rw [univ_fin_two_zmod2]
  have h1 : (![1, 1] : Fin 2 → ZMod 2) ∉ ({![1, 0], ![0, 1], ![0, 0]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ absurd (congr_fun h 1) (by decide),
      fun h ↦ absurd (congr_fun h 0) (by decide),
      fun h ↦ absurd (congr_fun h 0) (by decide)⟩
  have h2 : (![1, 0] : Fin 2 → ZMod 2) ∉ ({![0, 1], ![0, 0]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ absurd (congr_fun h 0) (by decide),
      fun h ↦ absurd (congr_fun h 0) (by decide)⟩
  have h3 : (![0, 1] : Fin 2 → ZMod 2) ∉ ({![0, 0]} : Finset _) := by
    simp only [Finset.mem_singleton]
    exact fun h ↦ absurd (congr_fun h 1) (by decide)
  have step {a : Fin 2 → ZMod 2} {s : Finset (Fin 2 → ZMod 2)} (ha : a ∉ s) :
      ((insert a s).filter fun x ↦ f x = 1).card =
        (if f a = 1 then 1 else 0) + (s.filter fun x ↦ f x = 1).card := by
    rw [Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (fun hm ↦ ha (Finset.mem_filter.mp hm).1), Nat.add_comm]
    · simp
  rw [step h1, step h2, step h3, Finset.filter_singleton]
  split_ifs <;> simp

end LocalHelpers

/-! ### Sheffer Stroke, Peirce Arrow, and the Diagonal Polynomial Equation -/

section ShefferAndDiagonalEquation

/-- A single binary Boolean operator `f` generates all `16` binary Boolean operators if and only if
`f = boolNandOp` (`↑`) or `f = boolNorOp` (`↓`). -/
theorem forall_binary_cloneGen_singleton_iff (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (∀ g : (Fin 2 → ZMod 2) → ZMod 2, CloneGen (binaryOpFamily {f}) g) ↔
      f = boolNandOp ∨ f = boolNorOp :=
  (isFunctionallyComplete_iff_forall_binary _).symm.trans
    (isFunctionallyComplete_binarySingleton_iff f)
/-- A binary Boolean operator `f` is a `(3-1)` or `(1-3)` operator that negates diagonal inputs
`f ![p, p] = p + 1` if and only if `f = boolNandOp` or `f = boolNorOp`. -/
theorem threeOne_or_oneThree_and_diag_neg_iff (f : (Fin 2 → ZMod 2) → ZMod 2) :
    ((IsThreeOneOp f ∨ IsOneThreeOp f) ∧ ∀ p : ZMod 2, f ![p, p] = p + 1) ↔
      f = boolNandOp ∨ f = boolNorOp := by
  rw [isThreeOneOp_or_isOneThreeOp_iff_not_isAffine, ← boolNandOp_or_boolNorOp_iff_odd_and_diag]
/-- A binary Boolean operator `f` has odd truth-table weight and negates diagonal inputs
`f ![p, p] = p + 1` if and only if `f = boolNandOp` or `f = boolNorOp` (Theorem 3.2). -/
theorem odd_card_and_diag_neg_iff (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (Odd (Finset.univ.filter fun x ↦ f x = 1).card ∧ ∀ p : ZMod 2, f ![p, p] = p + 1) ↔
      f = boolNandOp ∨ f = boolNorOp := by
  rw [← not_isAffineBoolFun_fin_two_iff, ← boolNandOp_or_boolNorOp_iff_odd_and_diag]

/-- Among all `16` binary Boolean operators, those satisfying the diagonal negation identity
`∀ p, f ![p, p] = p + 1` are precisely `boolNandOp`, `boolNorOp`, `negPOp`, and `negQOp`. -/
theorem diag_eq_add_one_iff_mem (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (∀ p : ZMod 2, f ![p, p] = p + 1) ↔
      f ∈ ({boolNandOp, boolNorOp, negPOp, negQOp} : Set ((Fin 2 → ZMod 2) → ZMod 2)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hdiag
    have h00 : f ![0, 0] = 1 := (hdiag 0).trans (by decide)
    have h11 : f ![1, 1] = 0 := (hdiag 1).trans (by decide)
    rcases zmod2_eq_zero_or_one (f ![1, 0]) with h10 | h10 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 1]) with h01 | h01
    · exact Or.inr (Or.inl (eq_op_of_vals boolNorOp h11 h10 h01 h00))
    · exact Or.inr (Or.inr (Or.inl (eq_op_of_vals negPOp h11 h10 h01 h00)))
    · exact Or.inr (Or.inr (Or.inr (eq_op_of_vals negQOp h11 h10 h01 h00)))
    · exact Or.inl (eq_op_of_vals boolNandOp h11 h10 h01 h00)
  · rintro (rfl | rfl | rfl | rfl) p <;> (fin_cases p <;> decide)

/-- The Sheffer stroke `boolNandOp` is the output complement of conjunction `boolAndOp`. -/
theorem boolNandOp_eq_boolOutputCompl_boolAndOp : boolNandOp = boolOutputCompl boolAndOp := op_ext
/-- The Peirce arrow `boolNorOp` is the output complement of disjunction `boolOrOp`. -/
theorem boolNorOp_eq_boolOutputCompl_boolOrOp : boolNorOp = boolOutputCompl boolOrOp := op_ext
/-- Adding `1` to `pbnfNormal boolNandOp` (`pq + 1`) recovers `pbnfNormal boolAndOp` (`pq`). -/
theorem pbnfNormal_boolNandOp_add_one :
    pbnfNormal boolNandOp + 1 = pbnfNormal boolAndOp := by
  rw [pbnfNormal_boolNandOp, pbnfNormal_boolAndOp, add_assoc, mvPoly_one_add_one, add_zero]
/-- Adding `1` to `pbnfNormal boolNorOp` (`(p + 1)(q + 1)`) recovers `pbnfNormal boolOrOp`. -/
theorem pbnfNormal_boolNorOp_add_one :
    pbnfNormal boolNorOp + 1 = pbnfNormal boolOrOp := by
  rw [pbnfNormal_boolNorOp, pbnfNormal_boolOrOp]
/-- Diagonal Sheffer identity `boolPolyP * boolPolyP + 1 = boolPolyP + 1` in $\mathcal{B}_2$. -/
theorem boolPolyP_nand_self : boolPolyP * boolPolyP + 1 = boolPolyP + 1 := by
  rw [boolPolyP_mul_self]
/-- Diagonal Peirce identity `(boolPolyP + 1) * (boolPolyP + 1) = boolPolyP + 1` in
$\mathcal{B}_2$. -/
theorem boolPolyP_nor_self : (boolPolyP + 1) * (boolPolyP + 1) = boolPolyP + 1 :=
  BooleanRing.mul_self (boolPolyP + 1)

/-- In `MvPolynomial (Fin 2) (ZMod 2)`, `pbnfNormal boolNandOp + pbnfNormal boolNorOp` simplifies
to `polyP + polyQ`. -/
theorem pbnfNormal_boolNandOp_add_boolNorOp :
    pbnfNormal boolNandOp + pbnfNormal boolNorOp = polyP + polyQ := by
  rw [pbnfNormal_boolNandOp, pbnfNormal_boolNorOp]
  calc (polyP * polyQ + 1) + (polyP + 1) * (polyQ + 1)
      = (polyP + polyQ) + (polyP * polyQ + polyP * polyQ) + (1 + 1) := by ring
    _ = polyP + polyQ := by rw [mvPoly_add_self, mvPoly_one_add_one, add_zero, add_zero]
/-- The Sheffer stroke and Peirce arrow agree at `(p, q)` if and only if `p = q`. -/
theorem boolNandOp_eq_boolNorOp_iff (p q : ZMod 2) :
    boolNandOp ![p, q] = boolNorOp ![p, q] ↔ p = q := by
  rcases zmod2_eq_zero_or_one p with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one q with rfl | rfl <;> decide
/-- Evaluating `pbnfNormal boolNandOp` and `pbnfNormal boolNorOp` at `![p, q]` yields equal values
if and only if `p = q`. -/
theorem eval_pbnfNormal_boolNandOp_eq_boolNorOp_iff (p q : ZMod 2) :
    MvPolynomial.eval ![p, q] (pbnfNormal boolNandOp) =
      MvPolynomial.eval ![p, q] (pbnfNormal boolNorOp) ↔ p = q := by
  rw [eval_pbnfNormal, eval_pbnfNormal, boolNandOp_eq_boolNorOp_iff]
/-- Along the diagonal `q = p`, `boolNandOp ![p, p] = boolNorOp ![p, p]`. -/
theorem boolNandOp_self_eq_boolNorOp_self (p : ZMod 2) :
    boolNandOp ![p, p] = boolNorOp ![p, p] :=
  (boolNandOp_eq_boolNorOp_iff p p).mpr rfl
/-- Diagonal evaluation of `boolNandOp` reproduces unary negation `boolNotOp`. -/
theorem boolNandOp_self_eq_boolNotOp (p : ZMod 2) :
    boolNandOp ![p, p] = boolNotOp ![p] := by
  rcases zmod2_eq_zero_or_one p with rfl | rfl <;> decide
/-- Diagonal evaluation of `boolNorOp` reproduces unary negation `boolNotOp`. -/
theorem boolNorOp_self_eq_boolNotOp (p : ZMod 2) :
    boolNorOp ![p, p] = boolNotOp ![p] := by
  rcases zmod2_eq_zero_or_one p with rfl | rfl <;> decide
/-- Constant evaluation `boolNandOp ![0, 0] = 1` (`0 ↑ 0 = 1`). -/
theorem boolNandOp_zero_zero : boolNandOp ![0, 0] = 1 := by decide
/-- Constant evaluation `boolNorOp ![0, 0] = 1` (`0 ↓ 0 = 1`). -/
theorem boolNorOp_zero_zero : boolNorOp ![0, 0] = 1 := by decide
/-- Constant evaluation `boolNandOp ![1, 1] = 0` (`1 ↑ 1 = 0`). -/
theorem boolNandOp_one_one : boolNandOp ![1, 1] = 0 := by decide
/-- Constant evaluation `boolNorOp ![1, 1] = 0` (`1 ↓ 1 = 0`). -/
theorem boolNorOp_one_one : boolNorOp ![1, 1] = 0 := by decide
/-- Constant evaluation `boolXorOp ![0, 0] = 0` (`0 ⇎ 0 = 0`). -/
theorem boolXorOp_zero_zero : boolXorOp ![0, 0] = 0 := by decide
/-- Constant evaluation `boolXorOp ![0, 0] ≠ 1` (`0 ⇎ 0 ≠ 1`). -/
theorem boolXorOp_zero_zero_ne_one : boolXorOp ![0, 0] ≠ 1 := by decide

end ShefferAndDiagonalEquation

/-! ### Arity Separation, Polynomial Embedding, and Five Binary Forms of Negation -/

section AritySeparationAndNegationRepresentations

/-- There are `4` unary Boolean operators `(Fin 1 → ZMod 2) → ZMod 2`. -/
theorem card_unaryOps_fin_one : Fintype.card ((Fin 1 → ZMod 2) → ZMod 2) = 4 := by simp
/-- The unary (`4`) and binary (`16`) Boolean operator spaces have distinct cardinalities. -/
theorem card_unaryOps_ne_card_binaryBoolOps :
    Fintype.card ((Fin 1 → ZMod 2) → ZMod 2) ≠ Fintype.card ((Fin 2 → ZMod 2) → ZMod 2) := by
  rw [card_unaryOps_fin_one, card_binaryBoolOps]; decide
/-- There is no bijection between unary Boolean operators `(Fin 1 → ZMod 2) → ZMod 2` and binary
Boolean operators `(Fin 2 → ZMod 2) → ZMod 2`. -/
theorem not_nonempty_equiv_unary_binary_ops :
    ¬ Nonempty (((Fin 1 → ZMod 2) → ZMod 2) ≃ ((Fin 2 → ZMod 2) → ZMod 2)) :=
  fun ⟨e⟩ ↦ card_unaryOps_ne_card_binaryBoolOps (Fintype.card_congr e)

/-- Unary negation `boolNotOp` takes the value `1` on exactly `1` input in `Fin 1 → ZMod 2`
(Theorem 3.5). -/
theorem card_true_inputs_boolNotOp :
    (Finset.univ.filter fun x : Fin 1 → ZMod 2 ↦ boolNotOp x = 1).card = 1 := by
  have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {![1], ![0]} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [fin_one_vec_eta x]
    rcases zmod2_eq_zero_or_one (x 0) with hx | hx <;> simp [hx]
  rw [huniv, Finset.filter_insert, Finset.filter_singleton]
  simp [show (1 : ZMod 2) + 1 = 0 by decide]
/-- Binary negated selector `negPOp` takes the value `1` on `2` inputs in `Fin 2 → ZMod 2`
(Theorem 3.5). -/
theorem card_true_inputs_negPOp :
    (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ negPOp x = 1).card = 2 := by
  rw [card_filter_eq_one_fin_two]; decide
/-- Unary and binary Venn-diagram input domains have distinct sizes `2 ≠ 4` (Theorem 3.5). -/
theorem card_venn_regions_unary_ne_binary :
    Fintype.card (Fin 1 → ZMod 2) = 2 ∧
      Fintype.card (Fin 2 → ZMod 2) = 4 ∧
      Fintype.card (Fin 1 → ZMod 2) ≠ Fintype.card (Fin 2 → ZMod 2) := by
  refine ⟨by simp, by simp, ?_⟩
  simp
/-- Explicit CBNF / Venn-diagram true-region sets: `boolNotOp` occupies the single unary region
`{![0]}`, `p ↦ boolNandOp ![p, p]` occupies the two binary regions `{![0, 1], ![0, 0]}`
(areas 3 and 4), and `boolNandOp` occupies the three binary regions `{![1, 0], ![0, 1], ![0, 0]}`
(areas 2, 3, and 4) (Remark 3.4, Theorem 3.5). -/
theorem cbnf_true_regions_boolNotOp_vs_nand :
    (Finset.univ.filter fun x : Fin 1 → ZMod 2 ↦ boolNotOp x = 1) = {![0]} ∧
      (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ boolNandOp ![x 0, x 0] = 1) =
        {![0, 1], ![0, 0]} ∧
      (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ boolNandOp x = 1) =
        {![1, 0], ![0, 1], ![0, 0]} := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [fin_one_vec_eta x]
    rcases zmod2_eq_zero_or_one (x 0) with hx | hx <;> simp [hx]
  · ext x
    rw [fin_two_vec_eta x]
    rcases zmod2_eq_zero_or_one (x 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (x 1) with h1 | h1 <;> simp [h0, h1]
  · ext x
    rw [fin_two_vec_eta x]
    rcases zmod2_eq_zero_or_one (x 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (x 1) with h1 | h1 <;> simp [h0, h1]

/-- Lifts a unary Boolean operator `u : (Fin 1 → ZMod 2) → ZMod 2` to the binary Boolean operator
`x ↦ u ![x 0]` depending on the first coordinate. -/
@[expose] def liftUnaryOpToBinary (u : (Fin 1 → ZMod 2) → ZMod 2) :
    (Fin 2 → ZMod 2) → ZMod 2 :=
  fun x ↦ u ![x 0]
lemma liftUnaryOpToBinary_def (u : (Fin 1 → ZMod 2) → ZMod 2) :
    liftUnaryOpToBinary u = fun x ↦ u ![x 0] := rfl
@[simp, grind =] lemma liftUnaryOpToBinary_apply (u : (Fin 1 → ZMod 2) → ZMod 2)
    (x : Fin 2 → ZMod 2) :
    liftUnaryOpToBinary u x = u ![x 0] := rfl
/-- Lifting unary operators to the first binary coordinate is injective. -/
theorem liftUnaryOpToBinary_injective : Function.Injective liftUnaryOpToBinary := by
  intro u v huv; ext y; rw [fin_one_vec_eta y]; exact congr_fun huv ![y 0, 0]

/-- Leibniz-property separation in operator space: `boolNotOp` has true-input weight `1` while
`x ↦ boolNandOp ![x 0, x 0]` has true-input weight `2`, so equality in operator space only holds
after lifting `boolNotOp` via `liftUnaryOpToBinary` (Theorem 3.5). -/
theorem leibniz_weight_separation_boolNotOp_nandDiag :
    (Finset.univ.filter fun x : Fin 1 → ZMod 2 ↦ boolNotOp x = 1).card ≠
      (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ boolNandOp ![x 0, x 0] = 1).card ∧
      liftUnaryOpToBinary boolNotOp = (fun x : Fin 2 → ZMod 2 ↦ boolNandOp ![x 0, x 0]) := by
  refine ⟨?_, op_ext⟩
  rw [cbnf_true_regions_boolNotOp_vs_nand.1, cbnf_true_regions_boolNotOp_vs_nand.2.1,
    Finset.card_singleton, Finset.card_pair]
  · decide
  · intro h; exact absurd (congr_fun h 1) (by decide)

/-- Canonical `ZMod 2`-algebra embedding `MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2]
MvPolynomial (Fin 2) (ZMod 2)` sending the unary indeterminate `X 0` to `X 0` (`polyP`). -/
@[expose] noncomputable def embedUnaryPolyToBinary :
    MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin 2) (ZMod 2) :=
  MvPolynomial.rename fun _ ↦ 0
lemma embedUnaryPolyToBinary_def :
    embedUnaryPolyToBinary = MvPolynomial.rename (fun _ : Fin 1 ↦ (0 : Fin 2)) := rfl
@[simp, grind =] lemma eval_embedUnaryPolyToBinary (x : Fin 2 → ZMod 2)
    (P : MvPolynomial (Fin 1) (ZMod 2)) :
    MvPolynomial.eval x (embedUnaryPolyToBinary P) = MvPolynomial.eval ![x 0] P := by
  rw [embedUnaryPolyToBinary_def, MvPolynomial.eval_rename]
  have hx : (x ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = ![x 0] := by ext i; fin_cases i; rfl
  rw [hx]
@[simp, grind =] lemma embedUnaryPolyToBinary_X (i : Fin 1) :
    embedUnaryPolyToBinary (MvPolynomial.X i) = polyP := by
  rw [embedUnaryPolyToBinary_def, MvPolynomial.rename_X, polyP_def]
@[grind =] lemma embedUnaryPolyToBinary_C (c : ZMod 2) :
    embedUnaryPolyToBinary (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [embedUnaryPolyToBinary_def, MvPolynomial.rename_C]
/-- The polynomial algebra map `embedUnaryPolyToBinary` is injective. -/
theorem embedUnaryPolyToBinary_injective : Function.Injective embedUnaryPolyToBinary :=
  MvPolynomial.rename_injective _ (Function.injective_of_subsingleton _)

/-- Embedding the unary ANF polynomial `anfPoly u` into `MvPolynomial (Fin 2) (ZMod 2)` yields the
normal binary PBNF polynomial `pbnfNormal (liftUnaryOpToBinary u)`. -/
theorem embedUnaryPolyToBinary_anfPoly (u : (Fin 1 → ZMod 2) → ZMod 2) :
    embedUnaryPolyToBinary (anfPoly u) = pbnfNormal (liftUnaryOpToBinary u) := by
  have hml : IsMultilinearPoly (embedUnaryPolyToBinary (anfPoly u)) := by
    rw [anfPoly_def, map_sum, isMultilinearPoly_iff]
    intro m hm j
    classical
    have hmem : ∃ S ∈ (Finset.univ : Finset (Finset (Fin 1))),
        m ∈ (embedUnaryPolyToBinary
          (MvPolynomial.C (anfCoeff u S) * ∏ i ∈ S, MvPolynomial.X i)).support := by
      by_contra hall
      push Not at hall
      have h0 : (∑ S : Finset (Fin 1), embedUnaryPolyToBinary
          (MvPolynomial.C (anfCoeff u S) * ∏ i ∈ S, MvPolynomial.X i)).coeff m = 0 := by
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun S hS ↦ MvPolynomial.notMem_support_iff.mp (hall S hS)
      exact MvPolynomial.mem_support_iff.mp hm h0
    rcases hmem with ⟨S, _, hmS⟩
    have hS : S = ∅ ∨ S = {0} := by
      by_cases h0S : (0 : Fin 1) ∈ S
      · right; ext k; fin_cases k; simp [h0S]
      · left; ext k; fin_cases k; simp [h0S]
    rcases hS with rfl | rfl
    · simp only [Finset.prod_empty, mul_one, embedUnaryPolyToBinary_C] at hmS
      rcases zmod2_eq_zero_or_one (anfCoeff u ∅) with hc | hc
      · rw [hc, map_zero] at hmS; simp at hmS
      · rw [hc, map_one, ← pbnfNormal_tautOp] at hmS
        exact isMultilinearPoly_pbnfNormal tautOp m hmS j
    · simp only [Finset.prod_singleton, map_mul, embedUnaryPolyToBinary_C,
        embedUnaryPolyToBinary_X] at hmS
      rcases zmod2_eq_zero_or_one (anfCoeff u {0}) with hc | hc
      · rw [hc, map_zero, zero_mul] at hmS; simp at hmS
      · rw [hc, map_one, one_mul, ← pbnfNormal_projPOp] at hmS
        exact isMultilinearPoly_pbnfNormal projPOp m hmS j
  exact eq_of_isMultilinearPoly_of_eval_eq hml (isMultilinearPoly_pbnfNormal _) fun x ↦ by
    rw [eval_embedUnaryPolyToBinary, eval_anfPoly, eval_pbnfNormal, liftUnaryOpToBinary_apply]

/-- Lifting unary negation `boolNotOp` to the first binary coordinate yields `negPOp`. -/
theorem liftUnaryOpToBinary_boolNotOp : liftUnaryOpToBinary boolNotOp = negPOp := op_ext
/-- Diagonalization `x ↦ boolNandOp ![x 0, x 0]` of the Sheffer stroke equals `negPOp`. -/
theorem nand_diag_eq_negPOp :
    (fun x : Fin 2 → ZMod 2 ↦ boolNandOp ![x 0, x 0]) = negPOp := op_ext
/-- Diagonalization `x ↦ boolNorOp ![x 0, x 0]` of the Peirce arrow equals `negPOp`. -/
theorem nor_diag_eq_negPOp :
    (fun x : Fin 2 → ZMod 2 ↦ boolNorOp ![x 0, x 0]) = negPOp := op_ext
/-- Applying `boolNandOp` to `p` and the transposed selector `qᵀ` equals `negPOp`. -/
theorem nand_transpose_projQOp_eq_negPOp :
    (fun x : Fin 2 → ZMod 2 ↦
      boolNandOp ![x 0, binaryTruthMatrixEquiv.symm (binaryTruthMatrix projQOp).transpose x]) =
      negPOp := by
  rw [transpose_binaryTruthMatrix_projQOp, ← binaryTruthMatrixEquiv_apply, Equiv.symm_apply_apply]
  exact nand_diag_eq_negPOp
/-- Transposing the truth matrix of `negQOp` (`q'`) recovers `negPOp` (`p'`). -/
theorem transpose_negQOp_eq_negPOp :
    binaryTruthMatrixEquiv.symm (binaryTruthMatrix negQOp).transpose = negPOp := by
  rw [transpose_binaryTruthMatrix_negQOp, ← binaryTruthMatrixEquiv_apply, Equiv.symm_apply_apply]
/-- Combined Proposition 3.6: all five binary representations of negation (`¬p`, `p'`, `p ↑ p`,
`p ↓ p`, `p ↑ qᵀ`, and `(q')ᵀ`) coincide with `negPOp` (Proposition 3.6). -/
theorem proposition_3_6 :
    liftUnaryOpToBinary boolNotOp = negPOp ∧
      (fun x : Fin 2 → ZMod 2 ↦ boolNandOp ![x 0, x 0]) = negPOp ∧
      (fun x : Fin 2 → ZMod 2 ↦ boolNorOp ![x 0, x 0]) = negPOp ∧
      (fun x : Fin 2 → ZMod 2 ↦
        boolNandOp ![x 0, binaryTruthMatrixEquiv.symm (binaryTruthMatrix projQOp).transpose x]) =
        negPOp ∧
      binaryTruthMatrixEquiv.symm (binaryTruthMatrix negQOp).transpose = negPOp :=
  ⟨liftUnaryOpToBinary_boolNotOp, nand_diag_eq_negPOp, nor_diag_eq_negPOp,
    nand_transpose_projQOp_eq_negPOp, transpose_negQOp_eq_negPOp⟩
/-- Embedding `anfPoly boolNotOp` into `MvPolynomial (Fin 2) (ZMod 2)` yields `polyP + 1`. -/
theorem embedUnaryPolyToBinary_anfPoly_boolNotOp :
    embedUnaryPolyToBinary (anfPoly boolNotOp) = polyP + 1 := by
  rw [embedUnaryPolyToBinary_anfPoly, liftUnaryOpToBinary_boolNotOp, pbnfNormal_negPOp]
/-- The normal PBNF polynomial of `x ↦ boolNandOp ![x 0, x 0]` (`p ↑ p`) equals `polyP + 1`. -/
theorem pbnfNormal_nand_diag_eq_polyP_add_one :
    pbnfNormal (fun x ↦ boolNandOp ![x 0, x 0]) = polyP + 1 := by
  rw [nand_diag_eq_negPOp, pbnfNormal_negPOp]
/-- In PBNF polynomial space, `pbnfNormal (fun x ↦ boolNandOp ![x 0, x 0])` coincides with the
embedded unary negation polynomial `embedUnaryPolyToBinary (anfPoly boolNotOp)` (Theorem 3.5). -/
theorem pbnfNormal_nand_diag_eq_embedUnary_boolNotOp :
    pbnfNormal (fun x ↦ boolNandOp ![x 0, x 0]) = embedUnaryPolyToBinary (anfPoly boolNotOp) := by
  rw [pbnfNormal_nand_diag_eq_polyP_add_one, embedUnaryPolyToBinary_anfPoly_boolNotOp]
/-- Extensional set equality of the PBNF polynomial singletons associated with `p ↑ p` and
embedded `¬p` (Theorem 3.5). -/
theorem quine_ext_set_nand_diag_eq_boolNotOp :
    {P : MvPolynomial (Fin 2) (ZMod 2) | P = pbnfNormal (fun x ↦ boolNandOp ![x 0, x 0])} =
      {P : MvPolynomial (Fin 2) (ZMod 2) | P = embedUnaryPolyToBinary (anfPoly boolNotOp)} := by
  rw [pbnfNormal_nand_diag_eq_embedUnary_boolNotOp]

/-- The embedded unary ANF polynomials span the 4-element symbol set `{0, polyP, polyP + 1, 1}` in
`MvPolynomial (Fin 2) (ZMod 2)` (Remark 3.4, Theorem 3.5). -/
theorem range_embedUnary_anfPoly :
    Set.range (fun u : (Fin 1 → ZMod 2) → ZMod 2 ↦ embedUnaryPolyToBinary (anfPoly u)) =
      {0, polyP, polyP + 1, 1} := by
  ext P
  simp only [Set.mem_range, embedUnaryPolyToBinary_anfPoly, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have u_ext {u : (Fin 1 → ZMod 2) → ZMod 2} {g : (Fin 2 → ZMod 2) → ZMod 2}
      (h1 : u ![1] = g ![1, 1] ∧ u ![1] = g ![1, 0])
      (h0 : u ![0] = g ![0, 1] ∧ u ![0] = g ![0, 0]) : liftUnaryOpToBinary u = g :=
    binaryBoolOp_ext h1.1 h1.2 h0.1 h0.2
  constructor
  · rintro ⟨u, rfl⟩
    rcases zmod2_eq_zero_or_one (u ![1]) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (u ![0]) with h0 | h0
    · left; rw [u_ext ⟨h1, h1⟩ ⟨h0, h0⟩ (g := contraOp), pbnfNormal_contraOp]
    · right; right; left; rw [u_ext ⟨h1, h1⟩ ⟨h0, h0⟩ (g := negPOp), pbnfNormal_negPOp]
    · right; left; rw [u_ext ⟨h1, h1⟩ ⟨h0, h0⟩ (g := projPOp), pbnfNormal_projPOp]
    · right; right; right; rw [u_ext ⟨h1, h1⟩ ⟨h0, h0⟩ (g := tautOp), pbnfNormal_tautOp]
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨fun _ ↦ 0, ?_⟩
      rw [show liftUnaryOpToBinary (fun _ ↦ (0 : ZMod 2)) = contraOp from op_ext,
        pbnfNormal_contraOp]
    · refine ⟨fun y ↦ y 0, ?_⟩
      rw [show liftUnaryOpToBinary (fun y : Fin 1 → ZMod 2 ↦ y 0) = projPOp from op_ext,
        pbnfNormal_projPOp]
    · exact ⟨boolNotOp, by rw [liftUnaryOpToBinary_boolNotOp, pbnfNormal_negPOp]⟩
    · refine ⟨fun _ ↦ 1, ?_⟩
      rw [show liftUnaryOpToBinary (fun _ ↦ (1 : ZMod 2)) = tautOp from op_ext, pbnfNormal_tautOp]

/-- Refutes the Remark 3.4 symbol-set typo `y = (0, p, p + 1, 0)` omitting `1`:
`{0, polyP, polyP + 1, 0}` does not equal `{0, polyP, polyP + 1, 1}` since `1` evaluates to `1`
while `0, polyP, polyP + 1` vanish or evaluate to `0` at `![0, 0]` or `![1, 1]` (Remark 3.4). -/
theorem remark_3_4_symbol_set_typo_ne :
    ({0, polyP, polyP + 1, (0 : MvPolynomial (Fin 2) (ZMod 2))} :
        Set (MvPolynomial (Fin 2) (ZMod 2))) ≠
      {0, polyP, polyP + 1, 1} := by
  intro h
  have hmem : (1 : MvPolynomial (Fin 2) (ZMod 2)) ∈
      ({0, polyP, polyP + 1, (0 : MvPolynomial (Fin 2) (ZMod 2))} :
        Set (MvPolynomial (Fin 2) (ZMod 2))) := by
    rw [h]; simp
  rcases hmem with h0 | hp | hp1 | h0
  · have := congrArg (MvPolynomial.eval ![0, 0]) h0
    simp only [map_one, map_zero] at this
    revert this; decide
  · have := congrArg (MvPolynomial.eval ![0, 0]) hp
    simp only [map_one, eval_polyP] at this
    revert this; decide
  · have := congrArg (MvPolynomial.eval ![1, 0]) hp1
    simp only [eval_polyP, map_add, map_one] at this
    revert this; decide
  · have := congrArg (MvPolynomial.eval ![0, 0]) h0
    simp only [map_one, map_zero] at this
    revert this; decide

end AritySeparationAndNegationRepresentations

/-! ### Self-Dual Implication Pair vs Affine Biconditional/XOR Pair -/

section ImplicationPairsAndChurchShift

/-- Material implication and converse nonimplication `{boolImpOp, boolConvNimpOp}` (`⇒` and `⇍`)
generate all `16` binary Boolean operators. -/
theorem forall_binary_cloneGen_imp_convNimp :
    ∀ g : (Fin 2 → ZMod 2) → ZMod 2,
      CloneGen (binaryOpFamily {boolImpOp, boolConvNimpOp}) g :=
  (isFunctionallyComplete_iff_forall_binary _).mp isFunctionallyComplete_imp_convNimp
/-- Adding `boolImpOp` (`1011`) and `boolConvNimpOp` (`0010`) yields `boolIffOp` (`1001`). -/
theorem boolImpOp_add_boolConvNimpOp : boolImpOp + boolConvNimpOp = boolIffOp := op_ext
/-- Adding `pbnfNormal boolImpOp` and `pbnfNormal boolConvNimpOp` yields `polyP + polyQ + 1`. -/
theorem pbnfNormal_boolImpOp_add_boolConvNimpOp :
    pbnfNormal boolImpOp + pbnfNormal boolConvNimpOp = polyP + polyQ + 1 := by
  rw [pbnfNormal_boolImpOp, pbnfNormal_boolConvNimpOp]
  calc (polyP * (polyQ + 1) + 1) + (polyP + 1) * polyQ
      = (polyP + polyQ + 1) + (polyP * polyQ + polyP * polyQ) := by ring
    _ = polyP + polyQ + 1 := by rw [mvPoly_add_self, add_zero]

/-- Binary conjunction `boolAndOp` is not generated by `{boolIffOp, boolXorOp}` (`⇔` and `⇎`). -/
theorem not_cloneGen_iff_xor_boolAndOp :
    ¬ CloneGen (binaryOpFamily {boolIffOp, boolXorOp}) boolAndOp :=
  fun h ↦ not_isAffineBoolFun_boolAndOp (isAffineBoolFun_of_cloneGen_iff_xor h)
/-- The affine pair `{boolIffOp, boolXorOp}` (`⇔` and `⇎`) does not generate all `16` binary
Boolean operators. -/
theorem not_forall_binary_cloneGen_iff_xor :
    ¬ ∀ g : (Fin 2 → ZMod 2) → ZMod 2,
      CloneGen (binaryOpFamily {boolIffOp, boolXorOp}) g :=
  fun h ↦ not_cloneGen_iff_xor_boolAndOp (h boolAndOp)
/-- Adding `pbnfNormal boolIffOp` (`p + q + 1`) and `pbnfNormal boolXorOp` (`p + q`) gives `1`. -/
theorem pbnfNormal_boolIffOp_add_boolXorOp :
    pbnfNormal boolIffOp + pbnfNormal boolXorOp = 1 := by
  rw [pbnfNormal_boolIffOp, pbnfNormal_boolXorOp]
  calc (polyP + polyQ + 1) + (polyP + polyQ)
      = 1 + (polyP + polyP) + (polyQ + polyQ) := by ring
    _ = 1 := by rw [mvPoly_add_self, mvPoly_add_self, add_zero, add_zero]
/-- Adding `boolIffOp` (`1001`) and `boolXorOp` (`0110`) yields `tautOp` (`1111`). -/
theorem boolIffOp_add_boolXorOp : boolIffOp + boolXorOp = tautOp := op_ext
/-- Pointwise multiplication of `boolIffOp` (`1001`) and `boolXorOp` (`0110`) vanishes (`0000`). -/
theorem boolIffOp_mul_boolXorOp : boolIffOp * boolXorOp = 0 := op_ext
/-- Truth vector `![0, 0, 0, 0]` of `boolIffOp * boolXorOp`. -/
theorem binaryTruthVec_boolIffOp_mul_boolXorOp :
    binaryTruthVec (boolIffOp * boolXorOp) = ![0, 0, 0, 0] := by
  rw [boolIffOp_mul_boolXorOp]; ext k; fin_cases k <;> rfl

private lemma eq_off_diag_of_mem_subring_iff_xor {g : (Fin 2 → ZMod 2) → ZMod 2}
    (hg : g ∈ Subring.closure ({boolIffOp, boolXorOp} : Set ((Fin 2 → ZMod 2) → ZMod 2))) :
    g ![1, 0] = g ![0, 1] := by
  refine Subring.closure_induction (fun f hf ↦ ?_) rfl rfl
    (fun _ _ _ _ hx hy ↦ congrArg₂ (· + ·) hx hy)
    (fun _ _ hx ↦ congrArg Neg.neg hx)
    (fun _ _ _ _ hx hy ↦ congrArg₂ (· * ·) hx hy) hg
  rcases hf with rfl | rfl <;> decide

/-- First selector `projPOp` (`p`) does not lie in the Boolean subring generated by `boolIffOp` and
`boolXorOp` under `+` and `*`. -/
theorem projPOp_notMem_subring_closure_iff_xor :
    projPOp ∉ Subring.closure ({boolIffOp, boolXorOp} : Set ((Fin 2 → ZMod 2) → ZMod 2)) :=
  fun h ↦ absurd (eq_off_diag_of_mem_subring_iff_xor h) (by decide)
/-- Second selector `projQOp` (`q`) does not lie in the Boolean subring generated by `boolIffOp`
and `boolXorOp` under `+` and `*`. -/
theorem projQOp_notMem_subring_closure_iff_xor :
    projQOp ∉ Subring.closure ({boolIffOp, boolXorOp} : Set ((Fin 2 → ZMod 2) → ZMod 2)) :=
  fun h ↦ absurd (eq_off_diag_of_mem_subring_iff_xor h) (by decide)
/-- Output complementation of `boolImpOp` (`p ⇒ q`) equals nonimplication `boolNimpOp` (`p ⇏ q`). -/
theorem boolOutputCompl_boolImpOp_eq_boolNimpOp :
    boolOutputCompl boolImpOp = boolNimpOp := op_ext
/-- Output complementation of `boolImpOp` (`0100`) differs from its Church dual `boolConvNimpOp`
(`0010`). -/
theorem boolOutputCompl_boolImpOp_ne_boolConvNimpOp :
    boolOutputCompl boolImpOp ≠ boolConvNimpOp :=
  fun h ↦ absurd (congr_fun h ![1, 0]) (by decide)
/-- On the PBNF polynomial side, `pbnfNormal (boolOutputCompl boolImpOp)` (`p(q + 1)`) differs from
`pbnfNormal boolConvNimpOp` (`(p + 1)q`). -/
theorem pbnfNormal_boolOutputCompl_boolImpOp_ne_boolConvNimpOp :
    pbnfNormal (boolOutputCompl boolImpOp) ≠ pbnfNormal boolConvNimpOp :=
  fun h ↦ boolOutputCompl_boolImpOp_ne_boolConvNimpOp (pbnfNormal_injective h)
/-- Adding `boolXorOp` (`0110`) to `boolOutputCompl boolImpOp` (`0100`) produces `boolConvNimpOp`
(`0010`). -/
theorem boolOutputCompl_boolImpOp_add_boolXorOp :
    boolOutputCompl boolImpOp + boolXorOp = boolConvNimpOp := op_ext
/-- Adding `pbnfNormal boolXorOp` (`p + q`) to `pbnfNormal boolNimpOp` (`p(q + 1)`) yields
`pbnfNormal boolConvNimpOp` (`(p + 1)q`). -/
theorem pbnfNormal_boolNimpOp_add_boolXorOp :
    pbnfNormal boolNimpOp + pbnfNormal boolXorOp = pbnfNormal boolConvNimpOp := by
  rw [pbnfNormal_boolNimpOp, pbnfNormal_boolXorOp, pbnfNormal_boolConvNimpOp]
  calc polyP * (polyQ + 1) + (polyP + polyQ)
      = (polyP + 1) * polyQ + (polyP + polyP) := by ring
    _ = (polyP + 1) * polyQ := by rw [mvPoly_add_self, add_zero]
/-- Adding `boolXorOp` (`p + q`) to `projPOp` (`p`) shifts the first selector to `projQOp` (`q`). -/
theorem projPOp_add_boolXorOp : projPOp + boolXorOp = projQOp := op_ext
/-- Transposing the $2 \times 2$ truth matrix of `projPOp` (`p`) yields the truth matrix of
`projQOp` (`q`). -/
theorem transpose_binaryTruthMatrix_projPOp :
    (binaryTruthMatrix projPOp).transpose = binaryTruthMatrix projQOp := by
  rw [← transpose_binaryTruthMatrix_projQOp, Matrix.transpose_transpose]

end ImplicationPairsAndChurchShift

end Papers.arxiv_2602_11848
