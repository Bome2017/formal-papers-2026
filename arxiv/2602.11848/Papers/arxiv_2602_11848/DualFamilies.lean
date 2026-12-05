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
public import Papers.arxiv_2602_11848.Families

/-!
# Complement, Pullback, and Pullback-Complement PBNF Transform Families (`arXiv:2602.11848v1`, §2)

Formalizes the complement family $\mathcal{H}'$, pullback family $\mathcal{H}''$, and
pullback-complement family $\mathcal{H}^{**}$ of binary Polynomial Boolean Normal Form (PBNF)
transforms, De Morgan and Church dualities, $2 \times 2$ truth-matrix mirror/complement actions,
and Section 2 table discrepancy counterexamples from Pelle Brooke Borgeke,
*PBNF-transform as a formulation of Propositional Calculus, II* (`arXiv:2602.11848v1`,
`document.tex`, lines 110–202).

## Main declarations

- `Papers.arxiv_2602_11848.pbnfCompl_boolAndOp` through
  `Papers.arxiv_2602_11848.pbnfCompl_contraOp`: all 16 binary operator polynomials in the
  complement family $\mathcal{H}'$ (`g(p, q, 0)`).
- `Papers.arxiv_2602_11848.deMorgan_and`,
  `Papers.arxiv_2602_11848.pbnfCompl_iff_deMorgan_and`,
  `Papers.arxiv_2602_11848.pbnfNormal_deMorgan_and_rhs`: De Morgan law verification in
  $\mathcal{H}'$ and $\mathcal{H}^*$.
- `Papers.arxiv_2602_11848.pbnfPullback_projPOp` through
  `Papers.arxiv_2602_11848.pbnfPullbackCompl_contraOp`: all 16 binary operator polynomials in
  the pullback family $\mathcal{H}''$ (`g(p', q', 1)`) and pullback-complement family
  $\mathcal{H}^{**}$ (`g(p', q', 0)`).
- `Papers.arxiv_2602_11848.contrapositive_boolImpOp`,
  `Papers.arxiv_2602_11848.contrapositive_boolConvImpOp`,
  `Papers.arxiv_2602_11848.pbnfPullback_contrapositive_boolImpOp`,
  `Papers.arxiv_2602_11848.pbnfPullbackCompl_contrapositive_boolImpOp`,
  `Papers.arxiv_2602_11848.pbnfPullback_contrapositive_boolConvImpOp`,
  `Papers.arxiv_2602_11848.pbnfPullbackCompl_contrapositive_boolConvImpOp`: contrapositive
  identities and their PBNF polynomials across all four families.
- `Papers.arxiv_2602_11848.boolChurchDual_tautOp` through
  `Papers.arxiv_2602_11848.boolChurchDual_boolNorOp`: Church dual correspondences from
  Section 2, Footnote 2.
- `Papers.arxiv_2602_11848.eval_zero_pbnfCompl_boolXorOp_ne`,
  `Papers.arxiv_2602_11848.eval_one_pbnfPullbackCompl_projPOp_ne`,
  `Papers.arxiv_2602_11848.eval_one_pbnfPullbackCompl_projQOp_ne`,
  `Papers.arxiv_2602_11848.eval_one_zero_pbnfPullback_contrapositive_boolImpOp_ne`,
  `Papers.arxiv_2602_11848.eval_zero_pbnfPullback_contraOp_ne`,
  `Papers.arxiv_2602_11848.eval_zero_pbnfPullbackCompl_contraOp_ne`: concrete counterexamples
  refuting typographical entries in the Section 2 tables.

## Source correspondence

- `document.tex` (`arXiv:2602.11848v1`, Section 2):
  - Theorem 2.3 (`lines 110–120`): `pbnfCompl_boolAndOp` through `pbnfCompl_contraOp`,
    `eval_zero_pbnfCompl_boolXorOp_ne`, `pbnfCompl_boolXorOp_ne_polyP_mul_polyQ`.
  - Example 2.4 (`lines 120–122`): `deMorgan_and`, `pbnfCompl_iff_deMorgan_and`,
    `pbnfNormal_deMorgan_and_rhs`.
  - Theorem 2.5 and Equations (2.4)–(2.5) (`lines 122–153`): `binaryTruthMatrix_eq_entries`,
    `binaryTruthMatrix_boolOutputCompl_eq_entries`,
    `binaryTruthMatrix_boolInputPullback_eq_entries`,
    `binaryTruthMatrix_boolChurchDual_eq_entries`, `pbnfPullback_projPOp` through
    `pbnfPullbackCompl_contraOp`, `contrapositive_boolImpOp`, `contrapositive_boolConvImpOp`,
    `pbnfPullback_contrapositive_boolImpOp`, `pbnfPullbackCompl_contrapositive_boolImpOp`,
    `pbnfPullback_contrapositive_boolConvImpOp`, `pbnfPullbackCompl_contrapositive_boolConvImpOp`.
  - Complete Summary Table and Footnote 2 (`lines 154–202`):
    `pbnfNormal_contrapositive_boolImpOp`, `pbnfCompl_contrapositive_boolImpOp`,
    `pbnfNormal_contrapositive_boolConvImpOp`, `pbnfCompl_contrapositive_boolConvImpOp`,
    `boolPoly_tautOp_normal_eq_one`, `boolPoly_tautOp_pullback_eq_one`,
    `boolPoly_contraOp_normal_eq_zero`, `boolPoly_contraOp_pullback_eq_zero`,
    `boolChurchDual_tautOp`, `boolChurchDual_boolOrOp`, `boolChurchDual_boolImpOp`,
    `boolChurchDual_boolIffOp`, `boolChurchDual_boolConvImpOp`, `boolChurchDual_boolNorOp`,
    `binaryTruthVec_boolInputPullback_boolOrOp`, `binaryTruthVec_churchDual_boolOrOp_example`,
    and the discrepancy counterexamples.
-/

public section

namespace Papers.arxiv_2602_11848

open BooleanFunction

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma fin_two_vec_eta (x : Fin 2 → ZMod 2) : x = ![x 0, x 1] := by
  ext i; fin_cases i <;> rfl
private lemma op_ext {f g : (Fin 2 → ZMod 2) → ZMod 2}
    (h : f ![1, 1] = g ![1, 1] ∧ f ![1, 0] = g ![1, 0] ∧
      f ![0, 1] = g ![0, 1] ∧ f ![0, 0] = g ![0, 0] := by decide) : f = g := by
  ext x; rw [fin_two_vec_eta x]
  rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
    simp only [hx0, hx1, h.1, h.2.1, h.2.2.1, h.2.2.2]
private lemma mvPoly_one_add_one : (1 : MvPolynomial (Fin 2) (ZMod 2)) + 1 = 0 := by
  rw [← map_one MvPolynomial.C, ← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
private lemma mvPoly_add_one_add_one (P : MvPolynomial (Fin 2) (ZMod 2)) :
    (P + 1) + 1 = P := by
  rw [add_assoc, mvPoly_one_add_one, add_zero]
private lemma polyInputPullback_zero :
    polyInputPullback (0 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
  rw [polyInputPullback_def, map_zero]
private lemma polyInputPullback_one :
    polyInputPullback (1 : MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
  rw [polyInputPullback_def, map_one]
private lemma polyInputPullback_add (P Q : MvPolynomial (Fin 2) (ZMod 2)) :
    polyInputPullback (P + Q) = polyInputPullback P + polyInputPullback Q := by
  rw [polyInputPullback_def, map_add, ← polyInputPullback_def, ← polyInputPullback_def]
private lemma polyInputPullback_mul (P Q : MvPolynomial (Fin 2) (ZMod 2)) :
    polyInputPullback (P * Q) = polyInputPullback P * polyInputPullback Q := by
  rw [polyInputPullback_def, map_mul, ← polyInputPullback_def, ← polyInputPullback_def]
private lemma polyInputPullback_polyP : polyInputPullback polyP = polyP + 1 := by
  rw [polyInputPullback_def, polyP_def, MvPolynomial.aeval_X]
private lemma polyInputPullback_polyQ : polyInputPullback polyQ = polyQ + 1 := by
  rw [polyInputPullback_def, polyQ_def, MvPolynomial.aeval_X]

/-! ### Complement Family $\mathcal{H}'$, De Morgan Equivalence, and Discrepancy Repair -/

section ComplementFamily

private lemma c0 {f : (Fin 2 → ZMod 2) → ZMod 2} {P : MvPolynomial (Fin 2) (ZMod 2)}
    (h : pbnfNormal f = P) : pbnfCompl f = P + 1 := by
  rw [pbnfCompl_eq_add_one, h]
private lemma c1 {f : (Fin 2 → ZMod 2) → ZMod 2} {P : MvPolynomial (Fin 2) (ZMod 2)}
    (h : pbnfNormal f = P + 1) : pbnfCompl f = P := by
  rw [pbnfCompl_eq_add_one, h, mvPoly_add_one_add_one]

/-- Complement PBNF polynomial `pbnfCompl boolAndOp = polyP * polyQ + 1`. -/
theorem pbnfCompl_boolAndOp : pbnfCompl boolAndOp = polyP * polyQ + 1 := c0 pbnfNormal_boolAndOp
/-- Complement PBNF polynomial `pbnfCompl projPOp = polyP + 1`. -/
theorem pbnfCompl_projPOp : pbnfCompl projPOp = polyP + 1 := c0 pbnfNormal_projPOp
/-- Complement PBNF polynomial `pbnfCompl negPOp = polyP`. -/
theorem pbnfCompl_negPOp : pbnfCompl negPOp = polyP := c1 pbnfNormal_negPOp
/-- Complement PBNF polynomial `pbnfCompl projQOp = polyQ + 1`. -/
theorem pbnfCompl_projQOp : pbnfCompl projQOp = polyQ + 1 := c0 pbnfNormal_projQOp
/-- Complement PBNF polynomial `pbnfCompl negQOp = polyQ`. -/
theorem pbnfCompl_negQOp : pbnfCompl negQOp = polyQ := c1 pbnfNormal_negQOp
/-- Complement PBNF polynomial `pbnfCompl boolOrOp = (polyP + 1) * (polyQ + 1)`. -/
theorem pbnfCompl_boolOrOp : pbnfCompl boolOrOp = (polyP + 1) * (polyQ + 1) :=
  c1 pbnfNormal_boolOrOp
/-- Complement PBNF polynomial `pbnfCompl boolImpOp = polyP * (polyQ + 1)`. -/
theorem pbnfCompl_boolImpOp : pbnfCompl boolImpOp = polyP * (polyQ + 1) := c1 pbnfNormal_boolImpOp
/-- Complement PBNF polynomial `pbnfCompl boolNimpOp = polyP * (polyQ + 1) + 1`. -/
theorem pbnfCompl_boolNimpOp : pbnfCompl boolNimpOp = polyP * (polyQ + 1) + 1 :=
  c0 pbnfNormal_boolNimpOp
/-- Complement PBNF polynomial `pbnfCompl boolConvImpOp = (polyP + 1) * polyQ`. -/
theorem pbnfCompl_boolConvImpOp : pbnfCompl boolConvImpOp = (polyP + 1) * polyQ :=
  c1 pbnfNormal_boolConvImpOp
/-- Complement PBNF polynomial `pbnfCompl boolConvNimpOp = (polyP + 1) * polyQ + 1`. -/
theorem pbnfCompl_boolConvNimpOp : pbnfCompl boolConvNimpOp = (polyP + 1) * polyQ + 1 :=
  c0 pbnfNormal_boolConvNimpOp
/-- Complement PBNF polynomial `pbnfCompl boolIffOp = polyP + polyQ`. -/
theorem pbnfCompl_boolIffOp : pbnfCompl boolIffOp = polyP + polyQ := c1 pbnfNormal_boolIffOp
/-- Complement PBNF polynomial `pbnfCompl boolXorOp = polyP + polyQ + 1`. -/
theorem pbnfCompl_boolXorOp : pbnfCompl boolXorOp = polyP + polyQ + 1 := c0 pbnfNormal_boolXorOp
/-- Complement PBNF polynomial `pbnfCompl boolNandOp = polyP * polyQ`. -/
theorem pbnfCompl_boolNandOp : pbnfCompl boolNandOp = polyP * polyQ := c1 pbnfNormal_boolNandOp
/-- Complement PBNF polynomial `pbnfCompl boolNorOp = (polyP + 1) * (polyQ + 1) + 1`. -/
theorem pbnfCompl_boolNorOp : pbnfCompl boolNorOp = (polyP + 1) * (polyQ + 1) + 1 :=
  c0 pbnfNormal_boolNorOp
/-- Complement PBNF polynomial `pbnfCompl tautOp = 0`. -/
theorem pbnfCompl_tautOp : pbnfCompl tautOp = 0 := by
  rw [pbnfCompl_eq_add_one, pbnfNormal_tautOp, mvPoly_one_add_one]
/-- Complement PBNF polynomial `pbnfCompl contraOp = 1`. -/
theorem pbnfCompl_contraOp : pbnfCompl contraOp = 1 := by
  rw [pbnfCompl_eq_add_one, pbnfNormal_contraOp, zero_add]
/-- Counterexample at `![0, 0]` distinguishing `pbnfCompl boolXorOp` from `polyP * polyQ`. -/
theorem eval_zero_pbnfCompl_boolXorOp_ne :
    MvPolynomial.eval ![0, 0] (pbnfCompl boolXorOp) ≠
      MvPolynomial.eval ![0, 0] (polyP * polyQ) := by
  rw [eval_pbnfCompl, map_mul, eval_polyP, eval_polyQ]; decide
/-- Polynomial inequality `pbnfCompl boolXorOp ≠ polyP * polyQ`. -/
theorem pbnfCompl_boolXorOp_ne_polyP_mul_polyQ : pbnfCompl boolXorOp ≠ polyP * polyQ :=
  fun h ↦ eval_zero_pbnfCompl_boolXorOp_ne (congrArg (MvPolynomial.eval ![0, 0]) h)
/-- De Morgan law expressing conjunction as `¬(¬p ∨ ¬q)`. -/
theorem deMorgan_and : boolAndOp =
    fun x : Fin 2 → ZMod 2 ↦ boolNotOp ![boolOrOp ![boolNotOp ![x 0], boolNotOp ![x 1]]] := op_ext
/-- In $\mathcal{H}'$, the De Morgan biconditional `(p ∧ q) ⇔ ¬(¬p ∨ ¬q)` maps to `0`. -/
theorem pbnfCompl_iff_deMorgan_and :
    pbnfCompl (fun x : Fin 2 → ZMod 2 ↦
      boolIffOp ![boolAndOp x, boolNotOp ![boolOrOp ![boolNotOp ![x 0], boolNotOp ![x 1]]]]) =
      0 :=
  (congrArg pbnfCompl op_ext).trans pbnfCompl_tautOp
/-- In $\mathcal{H}^*$, `¬(¬p ∨ ¬q)` simplifies directly to `polyP * polyQ`. -/
theorem pbnfNormal_deMorgan_and_rhs :
    pbnfNormal (fun x : Fin 2 → ZMod 2 ↦
      boolNotOp ![boolOrOp ![boolNotOp ![x 0], boolNotOp ![x 1]]]) = polyP * polyQ :=
  (congrArg pbnfNormal op_ext).trans pbnfNormal_boolAndOp

end ComplementFamily

/-! ### $2 \times 2$ Truth-Matrix Representations under Complement and Pullback -/

section MatrixRepresentations

/-- Explicit $2 \times 2$ truth-matrix entry layout `(x₁, x₂; x₃, x₄)` of `binaryTruthMatrix f`. -/
theorem binaryTruthMatrix_eq_entries (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthMatrix f = Matrix.of ![![f ![1, 1], f ![1, 0]], ![f ![0, 1], f ![0, 0]]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]
/-- Complement truth matrix `(x₁', x₂'; x₃', x₄')` of `boolOutputCompl f`. -/
theorem binaryTruthMatrix_boolOutputCompl_eq_entries (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthMatrix (boolOutputCompl f) =
      Matrix.of ![![f ![1, 1] + 1, f ![1, 0] + 1], ![f ![0, 1] + 1, f ![0, 0] + 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]
/-- Mirror truth matrix `(x₄, x₃; x₂, x₁)` of `boolInputPullback f`. -/
theorem binaryTruthMatrix_boolInputPullback_eq_entries (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthMatrix (boolInputPullback f) =
      Matrix.of ![![f ![0, 0], f ![0, 1]], ![f ![1, 0], f ![1, 1]]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [binaryTruthMatrix_apply, boolInputPullback_apply, Matrix.of_apply] <;>
    congr 1 <;> ext k <;> fin_cases k <;> decide
/-- Mirror-complement truth matrix `(x₄', x₃'; x₂', x₁')` of `boolChurchDual f`. -/
theorem binaryTruthMatrix_boolChurchDual_eq_entries (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthMatrix (boolChurchDual f) =
      Matrix.of ![![f ![0, 0] + 1, f ![0, 1] + 1], ![f ![1, 0] + 1, f ![1, 1] + 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [binaryTruthMatrix_apply, boolChurchDual_apply, Matrix.of_apply] <;>
    congr 2 <;> ext k <;> fin_cases k <;> decide

end MatrixRepresentations

/-! ### Pullback Family $\mathcal{H}''$ and Pullback-Complement Family $\mathcal{H}^{**}$ -/

section PullbackFamilies

private lemma pbM {f : (Fin 2 → ZMod 2) → ZMod 2} {P Q : MvPolynomial (Fin 2) (ZMod 2)}
    (h : pbnfNormal f = P)
    (hQ : polyInputPullback P = Q := by
      simp only [polyInputPullback_zero, polyInputPullback_one, polyInputPullback_add,
        polyInputPullback_mul, polyInputPullback_polyP, polyInputPullback_polyQ,
        mvPoly_add_one_add_one]) :
    pbnfPullback f = Q := by
  rw [pbnfPullback_eq_polyInputPullback, h, hQ]
private lemma pbc0 {f : (Fin 2 → ZMod 2) → ZMod 2} {P : MvPolynomial (Fin 2) (ZMod 2)}
    (h : pbnfPullback f = P) : pbnfPullbackCompl f = P + 1 := by
  rw [pbnfPullbackCompl_eq_pbnfPullback_add_one, h]
private lemma pbc1 {f : (Fin 2 → ZMod 2) → ZMod 2} {P : MvPolynomial (Fin 2) (ZMod 2)}
    (h : pbnfPullback f = P + 1) : pbnfPullbackCompl f = P := by
  rw [pbnfPullbackCompl_eq_pbnfPullback_add_one, h, mvPoly_add_one_add_one]

/-- Pullback PBNF polynomial `pbnfPullback projPOp = polyP + 1`. -/
theorem pbnfPullback_projPOp : pbnfPullback projPOp = polyP + 1 := pbM pbnfNormal_projPOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl projPOp = polyP`. -/
theorem pbnfPullbackCompl_projPOp : pbnfPullbackCompl projPOp = polyP :=
  pbc1 pbnfPullback_projPOp
/-- Pullback PBNF polynomial `pbnfPullback negPOp = polyP`. -/
theorem pbnfPullback_negPOp : pbnfPullback negPOp = polyP := pbM pbnfNormal_negPOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl negPOp = polyP + 1`. -/
theorem pbnfPullbackCompl_negPOp : pbnfPullbackCompl negPOp = polyP + 1 :=
  pbc0 pbnfPullback_negPOp
/-- Pullback PBNF polynomial `pbnfPullback projQOp = polyQ + 1`. -/
theorem pbnfPullback_projQOp : pbnfPullback projQOp = polyQ + 1 := pbM pbnfNormal_projQOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl projQOp = polyQ`. -/
theorem pbnfPullbackCompl_projQOp : pbnfPullbackCompl projQOp = polyQ :=
  pbc1 pbnfPullback_projQOp
/-- Pullback PBNF polynomial `pbnfPullback negQOp = polyQ`. -/
theorem pbnfPullback_negQOp : pbnfPullback negQOp = polyQ := pbM pbnfNormal_negQOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl negQOp = polyQ + 1`. -/
theorem pbnfPullbackCompl_negQOp : pbnfPullbackCompl negQOp = polyQ + 1 :=
  pbc0 pbnfPullback_negQOp
/-- Pullback PBNF polynomial `pbnfPullback boolAndOp = (polyP + 1) * (polyQ + 1)`. -/
theorem pbnfPullback_boolAndOp : pbnfPullback boolAndOp = (polyP + 1) * (polyQ + 1) :=
  pbM pbnfNormal_boolAndOp
/-- Pullback-complement polynomial `pbnfPullbackCompl boolAndOp = (polyP + 1) * (polyQ + 1) + 1`. -/
theorem pbnfPullbackCompl_boolAndOp : pbnfPullbackCompl boolAndOp = (polyP + 1) * (polyQ + 1) + 1 :=
  pbc0 pbnfPullback_boolAndOp
/-- Pullback PBNF polynomial `pbnfPullback boolOrOp = polyP * polyQ + 1`. -/
theorem pbnfPullback_boolOrOp : pbnfPullback boolOrOp = polyP * polyQ + 1 := pbM pbnfNormal_boolOrOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl boolOrOp = polyP * polyQ`. -/
theorem pbnfPullbackCompl_boolOrOp : pbnfPullbackCompl boolOrOp = polyP * polyQ :=
  pbc1 pbnfPullback_boolOrOp
/-- Pullback PBNF polynomial `pbnfPullback boolImpOp = (polyP + 1) * polyQ + 1`. -/
theorem pbnfPullback_boolImpOp : pbnfPullback boolImpOp = (polyP + 1) * polyQ + 1 :=
  pbM pbnfNormal_boolImpOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl boolImpOp = (polyP + 1) * polyQ`. -/
theorem pbnfPullbackCompl_boolImpOp : pbnfPullbackCompl boolImpOp = (polyP + 1) * polyQ :=
  pbc1 pbnfPullback_boolImpOp
/-- Pullback PBNF polynomial `pbnfPullback boolNimpOp = (polyP + 1) * polyQ`. -/
theorem pbnfPullback_boolNimpOp : pbnfPullback boolNimpOp = (polyP + 1) * polyQ :=
  pbM pbnfNormal_boolNimpOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl boolNimpOp = (polyP + 1) * polyQ + 1`. -/
theorem pbnfPullbackCompl_boolNimpOp : pbnfPullbackCompl boolNimpOp = (polyP + 1) * polyQ + 1 :=
  pbc0 pbnfPullback_boolNimpOp
/-- Pullback PBNF polynomial `pbnfPullback boolConvImpOp = polyP * (polyQ + 1) + 1`. -/
theorem pbnfPullback_boolConvImpOp : pbnfPullback boolConvImpOp = polyP * (polyQ + 1) + 1 :=
  pbM pbnfNormal_boolConvImpOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl boolConvImpOp = polyP * (polyQ + 1)`. -/
theorem pbnfPullbackCompl_boolConvImpOp : pbnfPullbackCompl boolConvImpOp = polyP * (polyQ + 1) :=
  pbc1 pbnfPullback_boolConvImpOp
/-- Pullback PBNF polynomial `pbnfPullback boolConvNimpOp = polyP * (polyQ + 1)`. -/
theorem pbnfPullback_boolConvNimpOp : pbnfPullback boolConvNimpOp = polyP * (polyQ + 1) :=
  pbM pbnfNormal_boolConvNimpOp
/-- Pullback-complement polynomial `pbnfPullbackCompl boolConvNimpOp = polyP * (polyQ + 1) + 1`. -/
theorem pbnfPullbackCompl_boolConvNimpOp :
    pbnfPullbackCompl boolConvNimpOp = polyP * (polyQ + 1) + 1 :=
  pbc0 pbnfPullback_boolConvNimpOp
/-- Pullback PBNF polynomial `pbnfPullback boolNorOp = polyP * polyQ`. -/
theorem pbnfPullback_boolNorOp : pbnfPullback boolNorOp = polyP * polyQ := pbM pbnfNormal_boolNorOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl boolNorOp = polyP * polyQ + 1`. -/
theorem pbnfPullbackCompl_boolNorOp : pbnfPullbackCompl boolNorOp = polyP * polyQ + 1 :=
  pbc0 pbnfPullback_boolNorOp
/-- Pullback PBNF polynomial `pbnfPullback boolNandOp = (polyP + 1) * (polyQ + 1) + 1`. -/
theorem pbnfPullback_boolNandOp : pbnfPullback boolNandOp = (polyP + 1) * (polyQ + 1) + 1 :=
  pbM pbnfNormal_boolNandOp
/-- Pullback-complement polynomial `pbnfPullbackCompl boolNandOp = (polyP + 1) * (polyQ + 1)`. -/
theorem pbnfPullbackCompl_boolNandOp : pbnfPullbackCompl boolNandOp = (polyP + 1) * (polyQ + 1) :=
  pbc1 pbnfPullback_boolNandOp
/-- Pullback PBNF polynomial `pbnfPullback boolIffOp = polyP + polyQ + 1`. -/
theorem pbnfPullback_boolIffOp : pbnfPullback boolIffOp = polyP + polyQ + 1 :=
  pbM pbnfNormal_boolIffOp (by
    simp only [polyInputPullback_add, polyInputPullback_polyP, polyInputPullback_polyQ,
      polyInputPullback_one]
    rw [show (polyP + 1 + (polyQ + 1)) + 1 = polyP + polyQ + (1 + 1) + 1 by ring,
      mvPoly_one_add_one, add_zero])
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl boolIffOp = polyP + polyQ`. -/
theorem pbnfPullbackCompl_boolIffOp : pbnfPullbackCompl boolIffOp = polyP + polyQ :=
  pbc1 pbnfPullback_boolIffOp
/-- Pullback PBNF polynomial `pbnfPullback boolXorOp = polyP + polyQ`. -/
theorem pbnfPullback_boolXorOp : pbnfPullback boolXorOp = polyP + polyQ :=
  pbM pbnfNormal_boolXorOp (by
    simp only [polyInputPullback_add, polyInputPullback_polyP, polyInputPullback_polyQ]
    rw [show polyP + 1 + (polyQ + 1) = polyP + polyQ + (1 + 1) by ring,
      mvPoly_one_add_one, add_zero])
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl boolXorOp = polyP + polyQ + 1`. -/
theorem pbnfPullbackCompl_boolXorOp : pbnfPullbackCompl boolXorOp = polyP + polyQ + 1 :=
  pbc0 pbnfPullback_boolXorOp
/-- Pullback PBNF polynomial `pbnfPullback tautOp = 1`. -/
theorem pbnfPullback_tautOp : pbnfPullback tautOp = 1 := pbM pbnfNormal_tautOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl tautOp = 0`. -/
theorem pbnfPullbackCompl_tautOp : pbnfPullbackCompl tautOp = 0 := by
  rw [pbnfPullbackCompl_eq_pbnfPullback_add_one, pbnfPullback_tautOp,
    mvPoly_one_add_one]
/-- Pullback PBNF polynomial `pbnfPullback contraOp = 0`. -/
theorem pbnfPullback_contraOp : pbnfPullback contraOp = 0 := pbM pbnfNormal_contraOp
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl contraOp = 1`. -/
theorem pbnfPullbackCompl_contraOp : pbnfPullbackCompl contraOp = 1 := by
  rw [pbnfPullbackCompl_eq_pbnfPullback_add_one, pbnfPullback_contraOp, zero_add]

/-! ### Contrapositives, Church Duals, Constant $\mathcal{B}_2$ Identities, and Discrepancies -/

/-- Contrapositive identity `(¬p ⇒ ¬q) = (p ⇐ q)` (`boolConvImpOp`). -/
theorem contrapositive_boolImpOp :
    (fun x : Fin 2 → ZMod 2 ↦ boolImpOp ![x 0 + 1, x 1 + 1]) = boolConvImpOp := op_ext
/-- Contrapositive identity `(¬p ⇐ ¬q) = (p ⇒ q)` (`boolImpOp`). -/
theorem contrapositive_boolConvImpOp :
    (fun x : Fin 2 → ZMod 2 ↦ boolConvImpOp ![x 0 + 1, x 1 + 1]) = boolImpOp := op_ext
/-- Normal PBNF polynomial `pbnfNormal (¬p ⇒ ¬q) = (polyP + 1) * polyQ + 1`. -/
theorem pbnfNormal_contrapositive_boolImpOp :
    pbnfNormal (fun x : Fin 2 → ZMod 2 ↦ boolImpOp ![x 0 + 1, x 1 + 1]) =
      (polyP + 1) * polyQ + 1 := by
  rw [contrapositive_boolImpOp, pbnfNormal_boolConvImpOp]
/-- Complement PBNF polynomial `pbnfCompl (¬p ⇒ ¬q) = (polyP + 1) * polyQ`. -/
theorem pbnfCompl_contrapositive_boolImpOp :
    pbnfCompl (fun x : Fin 2 → ZMod 2 ↦ boolImpOp ![x 0 + 1, x 1 + 1]) =
      (polyP + 1) * polyQ := by
  rw [contrapositive_boolImpOp, pbnfCompl_boolConvImpOp]
/-- Repaired pullback polynomial `pbnfPullback (¬p ⇒ ¬q) = polyP * (polyQ + 1) + 1`. -/
theorem pbnfPullback_contrapositive_boolImpOp :
    pbnfPullback (fun x : Fin 2 → ZMod 2 ↦ boolImpOp ![x 0 + 1, x 1 + 1]) =
      polyP * (polyQ + 1) + 1 := by
  rw [contrapositive_boolImpOp, pbnfPullback_boolConvImpOp]
/-- Pullback-complement polynomial `pbnfPullbackCompl (¬p ⇒ ¬q) = polyP * (polyQ + 1)`. -/
theorem pbnfPullbackCompl_contrapositive_boolImpOp :
    pbnfPullbackCompl (fun x : Fin 2 → ZMod 2 ↦ boolImpOp ![x 0 + 1, x 1 + 1]) =
      polyP * (polyQ + 1) := by
  rw [contrapositive_boolImpOp, pbnfPullbackCompl_boolConvImpOp]
/-- Normal PBNF polynomial `pbnfNormal (¬p ⇐ ¬q) = polyP * (polyQ + 1) + 1`. -/
theorem pbnfNormal_contrapositive_boolConvImpOp :
    pbnfNormal (fun x : Fin 2 → ZMod 2 ↦ boolConvImpOp ![x 0 + 1, x 1 + 1]) =
      polyP * (polyQ + 1) + 1 := by
  rw [contrapositive_boolConvImpOp, pbnfNormal_boolImpOp]
/-- Complement PBNF polynomial `pbnfCompl (¬p ⇐ ¬q) = polyP * (polyQ + 1)`. -/
theorem pbnfCompl_contrapositive_boolConvImpOp :
    pbnfCompl (fun x : Fin 2 → ZMod 2 ↦ boolConvImpOp ![x 0 + 1, x 1 + 1]) =
      polyP * (polyQ + 1) := by
  rw [contrapositive_boolConvImpOp, pbnfCompl_boolImpOp]
/-- Pullback PBNF polynomial `pbnfPullback (¬p ⇐ ¬q) = (polyP + 1) * polyQ + 1`. -/
theorem pbnfPullback_contrapositive_boolConvImpOp :
    pbnfPullback (fun x : Fin 2 → ZMod 2 ↦ boolConvImpOp ![x 0 + 1, x 1 + 1]) =
      (polyP + 1) * polyQ + 1 := by
  rw [contrapositive_boolConvImpOp, pbnfPullback_boolImpOp]
/-- Pullback-complement PBNF polynomial `pbnfPullbackCompl (¬p ⇐ ¬q) = (polyP + 1) * polyQ`. -/
theorem pbnfPullbackCompl_contrapositive_boolConvImpOp :
    pbnfPullbackCompl (fun x : Fin 2 → ZMod 2 ↦ boolConvImpOp ![x 0 + 1, x 1 + 1]) =
      (polyP + 1) * polyQ := by
  rw [contrapositive_boolConvImpOp, pbnfPullbackCompl_boolImpOp]
/-- Church dual of tautology `tautOp` is contradiction `contraOp` (`1 ↦ 0`). -/
theorem boolChurchDual_tautOp : boolChurchDual tautOp = contraOp := op_ext
/-- Church dual of disjunction `boolOrOp` is conjunction `boolAndOp` (`∨ ↦ ∧`). -/
theorem boolChurchDual_boolOrOp : boolChurchDual boolOrOp = boolAndOp := op_ext
/-- Church dual of material implication `boolImpOp` is converse nonimplication `boolConvNimpOp`. -/
theorem boolChurchDual_boolImpOp : boolChurchDual boolImpOp = boolConvNimpOp := op_ext
/-- Church dual of biconditional `boolIffOp` is exclusive-or `boolXorOp`. -/
theorem boolChurchDual_boolIffOp : boolChurchDual boolIffOp = boolXorOp := op_ext
/-- Church dual of converse implication `boolConvImpOp` is nonimplication `boolNimpOp`. -/
theorem boolChurchDual_boolConvImpOp : boolChurchDual boolConvImpOp = boolNimpOp := op_ext
/-- Church dual of Peirce arrow `boolNorOp` is Sheffer stroke `boolNandOp`. -/
theorem boolChurchDual_boolNorOp : boolChurchDual boolNorOp = boolNandOp := op_ext
/-- Truth vector `![0, 1, 1, 1]` of `boolInputPullback boolOrOp` in Section 2, Footnote 2. -/
theorem binaryTruthVec_boolInputPullback_boolOrOp :
    binaryTruthVec (boolInputPullback boolOrOp) = ![0, 1, 1, 1] := by
  ext k; rw [binaryTruthVec_def]; fin_cases k <;> decide
/-- Truth-vector decomposition `(0, 1, 1, 1) + (1, 1, 1, 1) = (1, 0, 0, 0)` of Church duality on
`boolOrOp` from Section 2, Footnote 2. -/
theorem binaryTruthVec_churchDual_boolOrOp_example :
    binaryTruthVec (boolInputPullback boolOrOp) + binaryTruthVec tautOp =
      binaryTruthVec boolAndOp := by
  rw [binaryTruthVec_boolInputPullback_boolOrOp, binaryTruthVec_tautOp, binaryTruthVec_boolAndOp]
  ext k; fin_cases k <;> decide
/-- In $\mathcal{B}_2$, `(boolPolyP + 1) * boolPolyP * boolPolyQ + 1 = 1` (row `ι₁`). -/
theorem boolPoly_tautOp_normal_eq_one : (boolPolyP + 1) * boolPolyP * boolPolyQ + 1 = 1 := by
  rw [add_mul, one_mul, BooleanRing.mul_self, BooleanRing.add_self, zero_mul, zero_add]
/-- In $\mathcal{B}_2$, `boolPolyP * (boolPolyP + 1) * (boolPolyQ + 1) + 1 = 1` (row `ι₁`). -/
theorem boolPoly_tautOp_pullback_eq_one :
    boolPolyP * (boolPolyP + 1) * (boolPolyQ + 1) + 1 = 1 := by
  rw [mul_add, mul_one, mul_add, mul_one, BooleanRing.mul_self, BooleanRing.add_self,
    zero_mul, zero_add, zero_add]
/-- In $\mathcal{B}_2$, `(boolPolyP + 1) * boolPolyP * boolPolyQ = 0`. -/
theorem boolPoly_contraOp_normal_eq_zero : (boolPolyP + 1) * boolPolyP * boolPolyQ = 0 := by
  rw [add_mul, one_mul, BooleanRing.mul_self, BooleanRing.add_self, zero_mul]
/-- In $\mathcal{B}_2$, `boolPolyP * (boolPolyP + 1) * (boolPolyQ + 1) = 0`. -/
theorem boolPoly_contraOp_pullback_eq_zero :
    boolPolyP * (boolPolyP + 1) * (boolPolyQ + 1) = 0 := by
  rw [mul_add, mul_one, mul_add, mul_one, BooleanRing.mul_self, BooleanRing.add_self,
    zero_mul, zero_add]
/-- Counterexample at `![1, 1]` refuting `polyP + 1` as `pbnfPullbackCompl projPOp`. -/
theorem eval_one_pbnfPullbackCompl_projPOp_ne :
    MvPolynomial.eval ![1, 1] (pbnfPullbackCompl projPOp) ≠
      MvPolynomial.eval ![1, 1] (polyP + 1) := by
  rw [eval_pbnfPullbackCompl, map_add, eval_polyP, map_one]; decide
/-- Polynomial inequality `pbnfPullbackCompl projPOp ≠ polyP + 1`. -/
theorem pbnfPullbackCompl_projPOp_ne_polyP_add_one : pbnfPullbackCompl projPOp ≠ polyP + 1 :=
  fun h ↦ eval_one_pbnfPullbackCompl_projPOp_ne
    (congrArg (MvPolynomial.eval ![1, 1]) h)
/-- Counterexample at `![1, 1]` refuting `polyQ + 1` as `pbnfPullbackCompl projQOp`. -/
theorem eval_one_pbnfPullbackCompl_projQOp_ne :
    MvPolynomial.eval ![1, 1] (pbnfPullbackCompl projQOp) ≠
      MvPolynomial.eval ![1, 1] (polyQ + 1) := by
  rw [eval_pbnfPullbackCompl, map_add, eval_polyQ, map_one]; decide
/-- Polynomial inequality `pbnfPullbackCompl projQOp ≠ polyQ + 1`. -/
theorem pbnfPullbackCompl_projQOp_ne_polyQ_add_one : pbnfPullbackCompl projQOp ≠ polyQ + 1 :=
  fun h ↦ eval_one_pbnfPullbackCompl_projQOp_ne
    (congrArg (MvPolynomial.eval ![1, 1]) h)
/-- Counterexample at `![1, 0]` refuting `(polyP + 1) * polyQ + 1` as `pbnfPullback (¬p ⇒ ¬q)`. -/
theorem eval_one_zero_pbnfPullback_contrapositive_boolImpOp_ne :
    MvPolynomial.eval ![1, 0]
        (pbnfPullback (fun x : Fin 2 → ZMod 2 ↦ boolImpOp ![x 0 + 1, x 1 + 1])) ≠
      MvPolynomial.eval ![1, 0] ((polyP + 1) * polyQ + 1) := by
  rw [eval_pbnfPullback, map_add, map_mul, map_add, eval_polyP, eval_polyQ, map_one]; decide
/-- Polynomial inequality `pbnfPullback (¬p ⇒ ¬q) ≠ (polyP + 1) * polyQ + 1`. -/
theorem pbnfPullback_contrapositive_boolImpOp_ne :
    pbnfPullback (fun x : Fin 2 → ZMod 2 ↦ boolImpOp ![x 0 + 1, x 1 + 1]) ≠
      (polyP + 1) * polyQ + 1 :=
  fun h ↦ eval_one_zero_pbnfPullback_contrapositive_boolImpOp_ne
    (congrArg (MvPolynomial.eval ![1, 0]) h)
/-- Counterexample at `![0, 0]` refuting `1` as `pbnfPullback contraOp`. -/
theorem eval_zero_pbnfPullback_contraOp_ne :
    MvPolynomial.eval ![0, 0] (pbnfPullback contraOp) ≠
      MvPolynomial.eval ![0, 0] (1 : MvPolynomial (Fin 2) (ZMod 2)) := by
  rw [eval_pbnfPullback, map_one]; decide
/-- Polynomial inequality `pbnfPullback contraOp ≠ 1`. -/
theorem pbnfPullback_contraOp_ne_one :
    pbnfPullback contraOp ≠ (1 : MvPolynomial (Fin 2) (ZMod 2)) :=
  fun h ↦ eval_zero_pbnfPullback_contraOp_ne
    (congrArg (MvPolynomial.eval ![0, 0]) h)
/-- Counterexample at `![0, 0]` refuting `0` as `pbnfPullbackCompl contraOp`. -/
theorem eval_zero_pbnfPullbackCompl_contraOp_ne :
    MvPolynomial.eval ![0, 0] (pbnfPullbackCompl contraOp) ≠
      MvPolynomial.eval ![0, 0] (0 : MvPolynomial (Fin 2) (ZMod 2)) := by
  rw [eval_pbnfPullbackCompl, map_zero]; decide
/-- Polynomial inequality `pbnfPullbackCompl contraOp ≠ 0`. -/
theorem pbnfPullbackCompl_contraOp_ne_zero :
    pbnfPullbackCompl contraOp ≠ (0 : MvPolynomial (Fin 2) (ZMod 2)) :=
  fun h ↦ eval_zero_pbnfPullbackCompl_contraOp_ne
    (congrArg (MvPolynomial.eval ![0, 0]) h)

end PullbackFamilies

end Papers.arxiv_2602_11848
