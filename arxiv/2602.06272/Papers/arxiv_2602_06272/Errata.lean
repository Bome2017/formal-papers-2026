module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pelle Brooke Borgeke,
"PBNF-transform as a formulation of Propositional Calculus, I", arXiv:2602.06272 (v1),
https://arxiv.org/abs/2602.06272. Original paper copyright (c) 2026 Pelle Brooke Borgeke,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (disclaimer of warranties: Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv-2602.06272/README.md. -/

public import Papers.arxiv_2602_06272.BooleanMatrices
public import Papers.arxiv_2602_06272.FamilyTables

/-!
# Consolidated Source Discrepancies, Counterexamples, and Repaired Theorems

Consolidates self-contained counterexamples on canonical carriers together with sharp repaired
theorems for the compiled-source statement discrepancies in Pelle Brooke Borgeke,
*"PBNF-transform as a formulation of Propositional Calculus, I"* (`arXiv:2602.06272v1`):

1. **Selector index-addition formulas** (Section 2, Equation (2.1));
2. **Selector-shift operator label on $(p_4, q_1)$** (Section 2, Equation (2.3), left);
3. **Pullback and pullback-complement constant rows** (Section 3, Principal Family Table);
4. **Lattice absorption, mixed associativity, and unary partition of unity** (Section 4,
   Definitions 4.3 and 4.6);
5. **Idempotence of joint vs. alternative denial and additive closure of Boolean $2 \times 2$
   matrices** (Section 4, Proposition 4.9).

## Main declarations

- **Section 2 selector index-addition counterexamples and Klein-four / coset repairs**:
  `selectorP_add_selectorQ_sum_three_collision`,
  `not_exists_mod4_index_selectorP_add_selectorQ`,
  `not_exists_mod2_index_admissible_selectorP_add`,
  `selectorP_add_selectorP_eq_selectorQ`,
  `selector_coset_and_involution_laws`.
- **Section 2 selector-shift operator-label counterexample and repair**:
  `evalOnVec4_opImp_selectorP_three_selectorQ_zero_ne_opConv`,
  `evalOnVec4_opImp_selectorP_three_selectorQ_zero_eq_opOr_and_ne_opConv`.
- **Section 3 pullback constant-row counterexamples and invariance repairs**:
  `eval_cubic_pullback_ne_pbnfPullback_opOne`,
  `eval_cubic_pullbackCompl_ne_pbnfPullbackCompl_opOne`,
  `eval_cubic_pullback_ne_pbnfPullback_opZero`,
  `eval_cubic_pullbackCompl_ne_pbnfPullbackCompl_opZero`,
  `booleanization_cubic_ne_pullback_constants`,
  `pbnfPullback_and_pullbackCompl_constants`,
  `pbnfFamilyEquiv_opOne_and_opZero`.
- **Section 4 Boolean-algebra absorption, mixed associativity, and partition repairs**:
  `compl_inf_eq_bot_and_sup_eq_top`,
  `compl_inf_ne_top_of_nontrivial`,
  `bool_and_not_eq_false_ne_true`,
  `lattice_inf_sup_self_eq_inf_sup_self`,
  `boolAlg_inf_sup_self_eq_self`,
  `exists_nontrivial_boolAlg_ne_and_absorption_eq`,
  `exists_bool_ne_and_inf_sup_self_eq`,
  `opP_ne_opQ_and_absorption_eq`,
  `lattice_inf_and_sup_assoc`,
  `distribLattice_mixed_assoc_iff_le`,
  `boolAlg_mixed_assoc_iff_le`,
  `distribLattice_two_var_mixed_assoc_iff_le`,
  `bool_two_var_mixed_assoc_false_true`,
  `exists_bool_mixed_assoc_ne`.
- **Section 4 Boolean $2 \times 2$ matrix idempotence and additive-closure repairs**:
  `vec4ToMat2_binaryOpNumberString_nand_and_nor`,
  `matNand_mul_self`,
  `matNand_mul_self_eq_matOr_ne_matNand`,
  `matNor_mul_self_and_isBoolMat2`,
  `isBoolMat2_iff_mem_repaired_set`,
  `matP_add_matNotP_sq_eq_zero_counterexample`,
  `matAnd_add_matP_sq_eq_zero_counterexample`,
  `boolMat2Finset_closure_and_commute_repair`.

## Source correspondence

`arXiv:2602.06272v1`:
- **Section 2, Equation (2.1)**: selector coset sums $p_i + p_j$ and $p_i + q_j$ on 4-place
  $\mathbb{Z}_2$ vectors (`selectorP`, `selectorQ`).
- **Section 2, Equation (2.3) left**: coordinatewise evaluation of $\Rightarrow$ on the selector
  pair $(p_4, q_1) = (1001, 1010)$ (`evalOnVec4`, `opImp`, `opOr`, `opConv`).
- **Section 3, Principal Family Table**: $\iota_1$ and $\iota_0$ entries in columns
  $\mathcal{H}'' = g(p', q', 1)$ (`pbnfPullback`) and $\mathcal{H}^{**} = g(p', q', 0)$
  (`pbnfPullbackCompl`).
- **Section 4, Definitions 4.3 and 4.6**: complement meet/join identities, lattice absorption
  $(x \land y) \lor x = x = x \land (y \lor x)$, individual associativity of $\land$ and $\lor$,
  and the exact order condition $z \le x$ for mixed associativity
  $(x \land y) \lor z = x \land (y \lor z)$ (matching the polynomial equation $r = pr$ solved in
  Section 1, Equation (1.6)).
- **Section 4, Proposition 4.9 and Section 5 $\mathcal{B}_2$ (Equations (5.4)--(5.6))**:
  idempotent $2 \times 2$ operator matrices over $\mathbb{Z}_2$, transposition and one-sided
  multiplicative closure, and the commutation criterion $AB = BA$ for additive closure.

## Formalization notes

- **Section 2, Equation (2.1) (`arXiv:2602.06272v1`)**:
  Under the 1-based ordering $p_1 = 1100, p_2 = 0110, p_3 = 0011, p_4 = 1001$ (`selectorP 0..3`)
  and $q_1 = 1010, q_2 = 0101$ (`selectorQ 0..1`), Equation (2.1) writes $p_i + p_j = q_{i+j}$ and
  $p_i + q_j = p_{i+j}$ for admissible selector pairs. Because $p_1 + q_2 = p_4$ (`selectorP 0 +
  selectorQ 1 = selectorP 3`) whereas $p_2 + q_1 = p_1$ (`selectorP 1 + selectorQ 0 = selectorP 0`)
  despite sharing 1-based index sum $1 + 2 = 2 + 1 = 3$, no function of $(i + j) \bmod 4$ can
  index $p_i + q_j$ (`selectorP_add_selectorQ_sum_three_collision`,
  `not_exists_mod4_index_selectorP_add_selectorQ`). Similarly, $(p_1, p_2)$ and $(p_1, p_4)$ are
  both distinct non-complementary pairs with $1 + 2 \equiv 1 + 4 \pmod 2$, yet $p_1 + p_2 = q_1$
  and $p_1 + p_4 = q_2$ (`not_exists_mod2_index_admissible_selectorP_add`). The repaired index
  laws (`selectorP_add_selectorP_eq_selectorQ`, `selector_coset_and_involution_laws`) express
  $+ q_1$ and $+ q_2$ via the Klein-four involutions $(0\,1)(2\,3)$ and $(0\,3)(1\,2)$, and
  $p_i + p_j$ on distinct non-complementary indices via $(i + j) \bmod 4$.
- **Section 2, Equation (2.3) left (`arXiv:2602.06272v1`)**:
  In Equation (2.3) (left), `\frac{\Rightarrow}{\Leftrightarrow}(p_4, q_1)` prints
  `(\Leftarrow & 1 1 1 0)`. Evaluating $\Rightarrow$ (`opImp`) coordinatewise on
  $(p_4, q_1) = (1001, 1010)$ (`selectorP 3`, `selectorQ 0`) indeed yields the printed bitstring
  $1110$, which is `binaryOpNumberString opOr` ($\lor$) rather than `binaryOpNumberString opConv`
  ($1101$, $\Leftarrow$) (`evalOnVec4_opImp_selectorP_three_selectorQ_zero_ne_opConv`,
  `evalOnVec4_opImp_selectorP_three_selectorQ_zero_eq_opOr_and_ne_opConv`).
- **Section 3, Principal Family Table (`arXiv:2602.06272v1`)**:
  The table lists $p(p+1)(q+1)$ under $\mathcal{H}'' = g(p', q', 1)$ and $p(p+1)(q+1) + 1$
  under $\mathcal{H}^{**} = g(p', q', 0)$ for $\iota_1$, and the reverse for $\iota_0$. Over
  $\mathbb{Z}_2$, $p(p+1)(q+1)$ evaluates identically to $0$ and $p(p+1)(q+1) + 1$ evaluates
  identically to $1$ (`eval_cubic_pullback_ne_pbnfPullback_opOne`,
  `eval_cubic_pullbackCompl_ne_pbnfPullbackCompl_opOne`,
  `eval_cubic_pullback_ne_pbnfPullback_opZero`,
  `eval_cubic_pullbackCompl_ne_pbnfPullbackCompl_opZero`,
  `booleanization_cubic_ne_pullback_constants`), whereas complementing inputs leaves constant
  operators invariant across all compatible selector bases (`pbnfFamilyEquiv_opOne_and_opZero`),
  giving `pbnfPullback opOne = 1`, `pbnfPullbackCompl opOne = 0`, `pbnfPullback opZero = 0`, and
  `pbnfPullbackCompl opZero = 1` (`pbnfPullback_and_pullbackCompl_constants`).
- **Section 4, Definitions 4.3 and 4.6 (`arXiv:2602.06272v1`)**:
  Definition 4.3 writes $1 = (x \land \lnot x)$ in prose where the partition of unity is the join
  $1 = x \lor \lnot x$ while $x \land \lnot x = 0$ (`compl_inf_eq_bot_and_sup_eq_top`,
  `compl_inf_ne_top_of_nontrivial`, `bool_and_not_eq_false_ne_true`). Definition 4.6 states that
  in a Boolean algebra $(x \land y) \lor x \neq x \land (y \lor x)$ in general unless $x = y$, and
  says "not the associative law" without separating individual associativity from mixed
  associativity. In every lattice, $(x \sqcap y) \sqcup x = x = x \sqcap (y \sqcup x)$ holds
  unconditionally by absorption (`lattice_inf_sup_self_eq_inf_sup_self`,
  `boolAlg_inf_sup_self_eq_self`), witnessed with $x \neq y$ in every nontrivial Boolean algebra
  (`exists_nontrivial_boolAlg_ne_and_absorption_eq`), on `Bool`
  (`exists_bool_ne_and_inf_sup_self_eq`), and on the distinct coordinate projections `opP ≠ opQ`
  (`opP_ne_opQ_and_absorption_eq`). Individual associativity holds in every lattice
  (`lattice_inf_and_sup_assoc`), while in any distributive lattice (hence every Boolean algebra)
  mixed associativity $(x \sqcap y) \sqcup z = x \sqcap (y \sqcup z)$ holds if and only if
  $z \le x$ (`distribLattice_mixed_assoc_iff_le`, `boolAlg_mixed_assoc_iff_le`,
  `distribLattice_two_var_mixed_assoc_iff_le`, `bool_two_var_mixed_assoc_false_true`,
  `exists_bool_mixed_assoc_ne`).
- **Section 4, Proposition 4.9 (`arXiv:2602.06272v1`)**:
  Proposition 4.9 lists $p, p', q, q', I, \land, \uparrow, \iota_0$ as Boolean ($M + M = 0$ and
  $M^2 = M$) and states that this set is closed under matrix addition and one-sided multiplication.
  Under the paper's primary numbering $N(\uparrow) = 0111$ (`matNand`) and $N(\downarrow) = 0001$
  (`matNor`), `matNand * matNand = matOr ≠ matNand` whereas `matNor * matNor = matNor`
  (`vec4ToMat2_binaryOpNumberString_nand_and_nor`, `matNand_mul_self`,
  `matNand_mul_self_eq_matOr_ne_matNand`, `matNor_mul_self_and_isBoolMat2`,
  `isBoolMat2_iff_mem_repaired_set`). Moreover, the 8-element idempotent set `boolMat2Finset` is
  not closed under matrix addition (`matP_add_matNotP_sq_eq_zero_counterexample`,
  `matAnd_add_matP_sq_eq_zero_counterexample`): for idempotent $2 \times 2$ matrices $A, B$ over
  $\mathbb{Z}_2$, $A + B$ is idempotent if and only if $AB = BA$, while transposition closure and
  one-sided multiplicative closure hold unconditionally
  (`boolMat2Finset_closure_and_commute_repair`). -/

@[expose] public section

namespace Papers.arxiv_2602_06272

/-! ### 1. Selector Index-Addition Counterexamples and Coset / Involution Repairs -/

section SelectorIndexDiscrepancy

/-- Distinct `p + q` sums at 1-based index pairs `(1, 2)` and `(2, 1)` sharing sum `3`:
`selectorP 0 + selectorQ 1 = selectorP 3` whereas `selectorP 1 + selectorQ 0 = selectorP 0`. -/
theorem selectorP_add_selectorQ_sum_three_collision :
    selectorP 0 + selectorQ 1 = selectorP 3 ∧
      selectorP 1 + selectorQ 0 = selectorP 0 ∧
      selectorP 3 ≠ selectorP 0 := by
  decide

/-- No modulo-`4` index function of the 1-based sum `(i + 1) + (j + 1)` can represent
`selectorP i + selectorQ j` for all `i : Fin 4` and `j : Fin 2`. -/
theorem not_exists_mod4_index_selectorP_add_selectorQ :
    ¬ ∃ idx : ZMod 4 → Fin 4, ∀ (i : Fin 4) (j : Fin 2),
      selectorP i + selectorQ j =
        selectorP (idx ((i.val + 1 : ZMod 4) + (j.val + 1 : ZMod 4))) := by
  rintro ⟨idx, hidx⟩
  have h01 := hidx 0 1
  have h10 := hidx 1 0
  have hsum : (((0 : Fin 4).val + 1 : ZMod 4) + ((1 : Fin 2).val + 1 : ZMod 4)) =
      (((1 : Fin 4).val + 1 : ZMod 4) + ((0 : Fin 2).val + 1 : ZMod 4)) := by
    decide
  rw [hsum, ← h10] at h01
  rcases selectorP_add_selectorQ_sum_three_collision with ⟨heq01, heq10, hne⟩
  rw [heq01, heq10] at h01
  exact hne h01

/-- No modulo-`2` index function of the 1-based sum `(i + 1) + (j + 1)` can represent
`selectorP i + selectorP j` across all distinct non-complementary pairs `i, j : Fin 4`. -/
theorem not_exists_mod2_index_admissible_selectorP_add :
    ¬ ∃ idx : ZMod 2 → Fin 2, ∀ i j : Fin 4,
      i ≠ j → selectorP i + selectorP j ≠ 1 →
        selectorP i + selectorP j =
          selectorQ (idx ((i.val + 1 : ZMod 2) + (j.val + 1 : ZMod 2))) := by
  rintro ⟨idx, hidx⟩
  have h01 := hidx 0 1 (by decide) (by decide)
  have h03 := hidx 0 3 (by decide) (by decide)
  have hmod2 : (((0 : Fin 4).val + 1 : ZMod 2) + ((1 : Fin 4).val + 1 : ZMod 2)) =
      (((0 : Fin 4).val + 1 : ZMod 2) + ((3 : Fin 4).val + 1 : ZMod 2)) := by
    decide
  rw [hmod2, ← h03] at h01
  exact absurd h01 (by decide)

/-- Repaired modulo-`4` index formula for `selectorP i + selectorP j`: for any distinct
non-complementary indices `i, j : Fin 4`, the sum equals `selectorQ 0` when
`(i.val + j.val) % 4 = 1` and `selectorQ 1` otherwise (when `(i.val + j.val) % 4 = 3`). -/
theorem selectorP_add_selectorP_eq_selectorQ {i j : Fin 4} (hne : i ≠ j)
    (hcompl : selectorP i + selectorP j ≠ 1) :
    selectorP i + selectorP j = selectorQ (if (i.val + j.val) % 4 = 1 then 0 else 1) := by
  revert i j hne hcompl
  decide

/-- Consolidated repaired selector addition laws: `+ selectorQ 0` acts on `selectorP` by the
Klein-four involution `(0 1)(2 3)`, `+ selectorQ 1` acts on `selectorP` by `(0 3)(1 2)`, and for
distinct non-complementary `i, j : Fin 4`, `selectorP i + selectorP j` is determined by
`(i.val + j.val) % 4`. -/
theorem selector_coset_and_involution_laws :
    (∀ i : Fin 4,
        selectorP i + selectorQ 0 = selectorP (Equiv.swap 0 1 (Equiv.swap 2 3 i))) ∧
      (∀ i : Fin 4,
        selectorP i + selectorQ 1 = selectorP (Equiv.swap 0 3 (Equiv.swap 1 2 i))) ∧
      (∀ i j : Fin 4, i ≠ j → selectorP i + selectorP j ≠ 1 →
        selectorP i + selectorP j = selectorQ (if (i.val + j.val) % 4 = 1 then 0 else 1)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hne hcompl ↦
    selectorP_add_selectorP_eq_selectorQ hne hcompl⟩
  · simpa using selectorP_add_selectorQ i 0
  · simpa using selectorP_add_selectorQ i 1

end SelectorIndexDiscrepancy

/-! ### 2. Selector-Shift Operator Label on `(p_4, q_1)` -/

section SelectorShiftDiscrepancy

/-- Evaluating material implication `opImp` (`⇒`) coordinatewise on `(selectorP 3, selectorQ 0)`
(`p_4 = 1001`, `q_1 = 1010`) does not yield the number string of converse implication `opConv`
(`⇐`, `1101`). -/
theorem evalOnVec4_opImp_selectorP_three_selectorQ_zero_ne_opConv :
    evalOnVec4 opImp (selectorP 3) (selectorQ 0) ≠ binaryOpNumberString opConv := by
  rw [evalOnVec4_opImp_selectorP_three_selectorQ_zero, binaryOpNumberString_opOr,
    binaryOpNumberString_opConv]
  decide

/-- Repaired selector-shift evaluation of `opImp` (`⇒`) on `(selectorP 3, selectorQ 0)`
(`p_4 = 1001`, `q_1 = 1010`): the resulting number string `![1, 1, 1, 0]` equals
`binaryOpNumberString opOr` (`∨`) and is distinct from `binaryOpNumberString opConv`
(`⇐`, `![1, 1, 0, 1]`). -/
theorem evalOnVec4_opImp_selectorP_three_selectorQ_zero_eq_opOr_and_ne_opConv :
    evalOnVec4 opImp (selectorP 3) (selectorQ 0) = binaryOpNumberString opOr ∧
      evalOnVec4 opImp (selectorP 3) (selectorQ 0) ≠ binaryOpNumberString opConv :=
  ⟨evalOnVec4_opImp_selectorP_three_selectorQ_zero,
    evalOnVec4_opImp_selectorP_three_selectorQ_zero_ne_opConv⟩

end SelectorShiftDiscrepancy

/-! ### 3. Pullback and Pullback-Complement Constant-Row Counterexamples and Repairs -/

section ConstantRowPullbackDiscrepancy

private lemma eval_X0_mul_compl_mul_compl_eq_zero (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x
      (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)) = 0 := by
  simp only [map_mul, map_add, map_one, MvPolynomial.eval_X]
  rw [BooleanFunction.mul_add_one_self, zero_mul]

/-- At every evaluation point `x : Fin 2 → ZMod 2`, the unreduced cubic polynomial
`X 0 * (X 0 + 1) * (X 1 + 1)` evaluates to `0`, whereas `pbnfPullback opOne` evaluates to `1`. -/
theorem eval_cubic_pullback_ne_pbnfPullback_opOne (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)) = 0 ∧
      MvPolynomial.eval x (pbnfPullback opOne) = 1 ∧
      MvPolynomial.eval x
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)) ≠
        MvPolynomial.eval x (pbnfPullback opOne) := by
  have hev0 := eval_X0_mul_compl_mul_compl_eq_zero x
  have hev1 : MvPolynomial.eval x (pbnfPullback opOne) = 1 := by
    rw [pbnfPullback_opOne, map_one]
  refine ⟨hev0, hev1, ?_⟩
  rw [hev0, hev1]
  decide

/-- At every evaluation point `x : Fin 2 → ZMod 2`, the shifted cubic polynomial
`X 0 * (X 0 + 1) * (X 1 + 1) + 1` evaluates to `1`, whereas `pbnfPullbackCompl opOne` evaluates
to `0`. -/
theorem eval_cubic_pullbackCompl_ne_pbnfPullbackCompl_opOne (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) = 1 ∧
      MvPolynomial.eval x (pbnfPullbackCompl opOne) = 0 ∧
      MvPolynomial.eval x
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) ≠
        MvPolynomial.eval x (pbnfPullbackCompl opOne) := by
  have hev1 : MvPolynomial.eval x
      (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) = 1 := by
    rw [map_add, eval_X0_mul_compl_mul_compl_eq_zero, map_one, zero_add]
  have hev0 : MvPolynomial.eval x (pbnfPullbackCompl opOne) = 0 := by
    rw [pbnfPullbackCompl_opOne, map_zero]
  refine ⟨hev1, hev0, ?_⟩
  rw [hev1, hev0]
  decide

/-- At every evaluation point `x : Fin 2 → ZMod 2`, the shifted cubic polynomial
`X 0 * (X 0 + 1) * (X 1 + 1) + 1` evaluates to `1`, whereas `pbnfPullback opZero` evaluates to
`0`. -/
theorem eval_cubic_pullback_ne_pbnfPullback_opZero (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) = 1 ∧
      MvPolynomial.eval x (pbnfPullback opZero) = 0 ∧
      MvPolynomial.eval x
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) ≠
        MvPolynomial.eval x (pbnfPullback opZero) := by
  have hev1 : MvPolynomial.eval x
      (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) = 1 := by
    rw [map_add, eval_X0_mul_compl_mul_compl_eq_zero, map_one, zero_add]
  have hev0 : MvPolynomial.eval x (pbnfPullback opZero) = 0 := by
    rw [pbnfPullback_opZero, map_zero]
  refine ⟨hev1, hev0, ?_⟩
  rw [hev1, hev0]
  decide

/-- At every evaluation point `x : Fin 2 → ZMod 2`, the unreduced cubic polynomial
`X 0 * (X 0 + 1) * (X 1 + 1)` evaluates to `0`, whereas `pbnfPullbackCompl opZero` evaluates to
`1`. -/
theorem eval_cubic_pullbackCompl_ne_pbnfPullbackCompl_opZero (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)) = 0 ∧
      MvPolynomial.eval x (pbnfPullbackCompl opZero) = 1 ∧
      MvPolynomial.eval x
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)) ≠
        MvPolynomial.eval x (pbnfPullbackCompl opZero) := by
  have hev0 := eval_X0_mul_compl_mul_compl_eq_zero x
  have hev1 : MvPolynomial.eval x (pbnfPullbackCompl opZero) = 1 := by
    rw [pbnfPullbackCompl_opZero, map_one]
  refine ⟨hev0, hev1, ?_⟩
  rw [hev0, hev1]
  decide

/-- Inside `CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))`, the cubic expression
`X 0 * (X 0 + 1) * (X 1 + 1)` is distinct from `pbnfPullback opOne` and `pbnfPullbackCompl opZero`,
and `X 0 * (X 0 + 1) * (X 1 + 1) + 1` is distinct from `pbnfPullbackCompl opOne` and
`pbnfPullback opZero`. -/
theorem booleanization_cubic_ne_pullback_constants :
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)) ≠
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) (pbnfPullback opOne) ∧
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) ≠
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) (pbnfPullbackCompl opOne) ∧
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) ≠
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) (pbnfPullback opZero) ∧
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
        (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)) ≠
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) (pbnfPullbackCompl opZero) := by
  have hne01 :
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) 0 ≠
        CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) 1 := by
    intro h
    have hev := congr_fun (congrArg BooleanFunction.booleanizationMvPolynomialEquiv h) ![0, 0]
    rw [BooleanFunction.booleanizationMvPolynomialEquiv_apply_mk,
      BooleanFunction.booleanizationMvPolynomialEquiv_apply_mk, map_zero, map_one] at hev
    exact absurd hev (by decide)
  have hmk0 :
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
          (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)) =
        CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) 0 := by
    rw [booleanization_mk_X0_mul_compl_mul_compl, map_zero]
  have hmk1 :
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
          (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) =
        CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) 1 := by
    rw [map_add, booleanization_mk_X0_mul_compl_mul_compl, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmk0, pbnfPullback_opOne]; exact hne01
  · rw [hmk1, pbnfPullbackCompl_opOne]; exact hne01.symm
  · rw [hmk1, pbnfPullback_opZero]; exact hne01.symm
  · rw [hmk0, pbnfPullbackCompl_opZero]; exact hne01

/-- Repaired constant-operator values in `pbnfPullback` (`g(p', q', 1)`) and `pbnfPullbackCompl`
(`g(p', q', 0)`): `pbnfPullback opOne = 1`, `pbnfPullbackCompl opOne = 0`,
`pbnfPullback opZero = 0`, and `pbnfPullbackCompl opZero = 1`. -/
theorem pbnfPullback_and_pullbackCompl_constants :
    pbnfPullback opOne = 1 ∧
      pbnfPullbackCompl opOne = 0 ∧
      pbnfPullback opZero = 0 ∧
      pbnfPullbackCompl opZero = 1 :=
  ⟨pbnfPullback_opOne, pbnfPullbackCompl_opOne, pbnfPullback_opZero, pbnfPullbackCompl_opZero⟩

/-- Across every compatible selector pair `(s₁, s₂)`, the PBNF polynomials of `opOne` and `opZero`
depend solely on the truth-reading parameter `a₀ : ZMod 2` (`a₀` for `opOne` and `1 + a₀` for
`opZero`), explaining why input complementation `(p, q) ↦ (p', q')` leaves constant rows
invariant. -/
theorem pbnfFamilyEquiv_opOne_and_opZero {s₁ s₂ : Fin 4 → ZMod 2}
    (hs : IsCompatibleSelectorPair s₁ s₂) (a₀ : ZMod 2) :
    (pbnfFamilyEquiv hs a₀ opOne).1 = MvPolynomial.C a₀ ∧
      (pbnfFamilyEquiv hs a₀ opZero).1 = MvPolynomial.C (1 + a₀) := by
  refine ⟨?_, ?_⟩
  · refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
      (pbnfFamilyEquiv hs a₀ opOne).2 (isMultilinearPoly_C a₀) fun x ↦ ?_
    obtain ⟨k, rfl⟩ := (selectorPairEquiv hs).surjective x
    rw [selectorPairEquiv_apply, eval_pbnfFamilyEquiv, MvPolynomial.eval_C,
      binaryOpNumberString_opOne]
    revert k a₀
    decide
  · refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
      (pbnfFamilyEquiv hs a₀ opZero).2 (isMultilinearPoly_C (1 + a₀)) fun x ↦ ?_
    obtain ⟨k, rfl⟩ := (selectorPairEquiv hs).surjective x
    rw [selectorPairEquiv_apply, eval_pbnfFamilyEquiv, MvPolynomial.eval_C,
      binaryOpNumberString_opZero]
    revert k a₀
    decide

end ConstantRowPullbackDiscrepancy

/-! ### 4. Lattice Absorption, Mixed Associativity, and Complement Partition Repairs -/

section BooleanAlgebraAbsorptionAndMixedAssoc

/-- In any Boolean algebra `B`, an element `x` and its complement `xᶜ` have meet `⊥` and join `⊤`
(the two-element partition of unity). -/
theorem compl_inf_eq_bot_and_sup_eq_top {B : Type*} [BooleanAlgebra B] (x : B) :
    x ⊓ xᶜ = ⊥ ∧ x ⊔ xᶜ = ⊤ :=
  ⟨inf_compl_eq_bot, sup_compl_eq_top⟩

/-- In any nontrivial Boolean algebra `B`, the meet `x ⊓ xᶜ` is strictly distinct from `⊤`. -/
theorem compl_inf_ne_top_of_nontrivial {B : Type*} [BooleanAlgebra B] [Nontrivial B] (x : B) :
    x ⊓ xᶜ ≠ ⊤ := by
  rw [inf_compl_eq_bot]
  exact bot_ne_top

/-- Concrete specialization on `Bool`: `(b && !b) = false`, `(b || !b) = true`, and
`(b && !b) ≠ true`. -/
theorem bool_and_not_eq_false_ne_true (b : Bool) :
    (b && !b) = false ∧ (b || !b) = true ∧ (b && !b) ≠ true := by
  cases b <;> decide

/-- In every lattice `L`, `(x ⊓ y) ⊔ x` and `x ⊓ (y ⊔ x)` are unconditionally equal for all
`x, y : L` because both sides reduce to `x` by lattice absorption. -/
theorem lattice_inf_sup_self_eq_inf_sup_self {L : Type*} [Lattice L] (x y : L) :
    (x ⊓ y) ⊔ x = x ⊓ (y ⊔ x) := by
  calc (x ⊓ y) ⊔ x
      = x ⊔ (x ⊓ y) := sup_comm _ _
    _ = x := sup_inf_self
    _ = x ⊓ (x ⊔ y) := inf_sup_self.symm
    _ = x ⊓ (y ⊔ x) := by rw [sup_comm]

/-- In every Boolean algebra `B`, both `(x ⊓ y) ⊔ x` and `x ⊓ (y ⊔ x)` equal `x` unconditionally
without requiring `x = y`. -/
theorem boolAlg_inf_sup_self_eq_self {B : Type*} [BooleanAlgebra B] (x y : B) :
    (x ⊓ y) ⊔ x = x ∧ x ⊓ (y ⊔ x) = x ∧ (x ⊓ y) ⊔ x = x ⊓ (y ⊔ x) := by
  refine ⟨?_, ?_, lattice_inf_sup_self_eq_inf_sup_self x y⟩
  · rw [sup_comm, sup_inf_self]
  · rw [sup_comm, inf_sup_self]

/-- In every nontrivial Boolean algebra `B` (`⊥ ≠ ⊤`), there exist distinct elements `x ≠ y`
satisfying `(x ⊓ y) ⊔ x = x ⊓ (y ⊔ x)`. -/
theorem exists_nontrivial_boolAlg_ne_and_absorption_eq {B : Type*} [BooleanAlgebra B]
    [Nontrivial B] :
    ∃ x y : B, x ≠ y ∧ (x ⊓ y) ⊔ x = x ⊓ (y ⊔ x) :=
  ⟨⊤, ⊥, top_ne_bot, lattice_inf_sup_self_eq_inf_sup_self ⊤ ⊥⟩

/-- Non-degenerate counterexample on the classical two-element Boolean algebra `Bool` (`false ≠
true`): `x = true` and `y = false` satisfy `x ≠ y` and `((x && y) || x) = (x && (y || x))`. -/
theorem exists_bool_ne_and_inf_sup_self_eq :
    ∃ x y : Bool, x ≠ y ∧ ((x && y) || x) = (x && (y || x)) :=
  ⟨true, false, by decide, by decide⟩

/-- On the binary operator Boolean algebra `Bool → Bool → Bool`, the two distinct coordinate
projections `opP` and `opQ` satisfy `opP ≠ opQ` while `(opP ∧ opQ) ∨ opP` and `opP ∧ (opQ ∨ opP)`
both equal `opP`. -/
theorem opP_ne_opQ_and_absorption_eq :
    opP ≠ opQ ∧
      (fun a b ↦ opOr (opAnd (opP a b) (opQ a b)) (opP a b)) = opP ∧
      (fun a b ↦ opAnd (opP a b) (opOr (opQ a b) (opP a b))) = opP := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have htf := congr_fun (congr_fun h true) false
    simp only [opP_apply, opQ_apply] at htf
    exact absurd htf (by decide)
  · ext a b; cases a <;> cases b <;> rfl
  · ext a b; cases a <;> cases b <;> rfl

/-- Individual associativity of meet (`⊓`) and join (`⊔`) holds unconditionally in every lattice
`L`. -/
theorem lattice_inf_and_sup_assoc {L : Type*} [Lattice L] (x y z : L) :
    (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z) ∧ (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z) :=
  ⟨inf_assoc x y z, sup_assoc x y z⟩

/-- Sharp characterization of mixed associativity in any distributive lattice `L`:
`(x ⊓ y) ⊔ z = x ⊓ (y ⊔ z)` holds if and only if `z ≤ x`. -/
theorem distribLattice_mixed_assoc_iff_le {L : Type*} [DistribLattice L] (x y z : L) :
    (x ⊓ y) ⊔ z = x ⊓ (y ⊔ z) ↔ z ≤ x := by
  refine ⟨fun h ↦ ?_, fun hzx ↦ ?_⟩
  · calc z ≤ (x ⊓ y) ⊔ z := le_sup_right
      _ = x ⊓ (y ⊔ z) := h
      _ ≤ x := inf_le_left
  · rw [inf_sup_left, inf_eq_right.mpr hzx]

/-- Sharp characterization of mixed associativity in any Boolean algebra `B`:
`(x ⊓ y) ⊔ z = x ⊓ (y ⊔ z)` holds if and only if `z ≤ x`. -/
theorem boolAlg_mixed_assoc_iff_le {B : Type*} [BooleanAlgebra B] (x y z : B) :
    (x ⊓ y) ⊔ z = x ⊓ (y ⊔ z) ↔ z ≤ x :=
  distribLattice_mixed_assoc_iff_le x y z

/-- Two-variable mixed-associativity specialization (`z = y`) in any distributive lattice `L`:
`(x ⊓ y) ⊔ y = x ⊓ (y ⊔ y)` holds if and only if `y ≤ x`. -/
theorem distribLattice_two_var_mixed_assoc_iff_le {L : Type*} [DistribLattice L] (x y : L) :
    (x ⊓ y) ⊔ y = x ⊓ (y ⊔ y) ↔ y ≤ x :=
  distribLattice_mixed_assoc_iff_le x y y

/-- Concrete witness on `Bool` for the failure of two-variable mixed associativity `(x ∧ y) ∨ y =
x ∧ (y ∨ y)` when `¬ (y ≤ x)`: at `x = false, y = true`, the left-hand side is `true` while the
right-hand side is `false`. -/
theorem bool_two_var_mixed_assoc_false_true :
    ((false && true) || true) = true ∧
      (false && (true || true)) = false ∧
      ((false && true) || true) ≠ (false && (true || true)) := by
  decide

/-- Existential witness on `Bool` confirming that three-variable (and two-variable) mixed
associativity of `&&` and `||` does not hold identically. -/
theorem exists_bool_mixed_assoc_ne :
    (∃ x y z : Bool, ((x && y) || z) ≠ (x && (y || z))) ∧
      (∃ x y : Bool, ((x && y) || y) ≠ (x && (y || y))) :=
  ⟨⟨false, false, true, by decide⟩, ⟨false, true, by decide⟩⟩

end BooleanAlgebraAbsorptionAndMixedAssoc

/-! ### 5. Boolean `2 × 2` Matrix Idempotence (`↓` vs `↑`) and Additive-Closure Repairs -/

section BooleanMatrixDiscrepancies

/-- Reshaping the 4-place number strings `binaryOpNumberString opNand` (`0111`) and
`binaryOpNumberString opNor` (`0001`) into $2 \times 2$ matrices yields `matNand` and `matNor`. -/
theorem vec4ToMat2_binaryOpNumberString_nand_and_nor :
    vec4ToMat2 (ZMod 2) (binaryOpNumberString opNand) = matNand ∧
      vec4ToMat2 (ZMod 2) (binaryOpNumberString opNor) = matNor := by
  rw [binaryOpNumberString_opNand, binaryOpNumberString_opNor, matNand_def, matNor_def]
  exact ⟨rfl, rfl⟩

/-- Under $2 \times 2$ matrix multiplication over `ZMod 2`, the Sheffer-stroke matrix `matNand`
(`0111`) squares to `Matrix.of ![![1, 1], ![1, 0]]`. -/
theorem matNand_mul_self :
    matNand * matNand = Matrix.of ![![(1 : ZMod 2), 1], ![1, 0]] := by
  decide

/-- Counterexample to idempotence of `matNand` (`0111`): `matNand * matNand = matOr ≠ matNand`, so
`¬ IsBoolMat2 matNand`. -/
theorem matNand_mul_self_eq_matOr_ne_matNand :
    matNand * matNand = matOr ∧
      matNand * matNand ≠ matNand ∧
      ¬ IsBoolMat2 matNand :=
  ⟨by decide, by decide, not_isBoolMat2_matNand⟩

/-- Confirmation that the joint-denial (NOR, `0001`) matrix `matNor` satisfies
`matNor * matNor = matNor` (`IsBoolMat2 matNor`). -/
theorem matNor_mul_self_and_isBoolMat2 :
    matNor * matNor = matNor ∧ IsBoolMat2 matNor :=
  ⟨(isBoolMat2_iff matNor).mp isBoolMat2_matNor, isBoolMat2_matNor⟩

/-- Exact classification of $2 \times 2$ matrices over `ZMod 2` satisfying `M + M = 0` and
`M * M = M`: they are precisely the eight matrices `{matIota0, matAnd, matNor, matP, matQ,
matNotP, matNotQ, matIff}` (`boolMat2Finset`), with `matNor` (`↓`) in place of `matNand` (`↑`). -/
theorem isBoolMat2_iff_mem_repaired_set (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    (M + M = 0 ∧ M * M = M) ↔
      M ∈ ({matIota0, matAnd, matNor, matP, matQ, matNotP, matNotQ, matIff} :
        Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  rw [← boolMat2Finset_def, mem_boolMat2Finset_iff, isBoolMat2_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mat2_add_self M, h⟩⟩

/-- First explicit non-commuting idempotent pair witnessing non-closure of `IsBoolMat2` under
matrix addition: `matP` and `matNotP` are both Boolean, fail to commute, and have sum
`matP + matNotP = matIota1` whose square is `0 ≠ matIota1`. -/
theorem matP_add_matNotP_sq_eq_zero_counterexample :
    IsBoolMat2 matP ∧ IsBoolMat2 matNotP ∧
      matP * matNotP ≠ matNotP * matP ∧
      matP + matNotP = matIota1 ∧
      (matP + matNotP) * (matP + matNotP) = 0 ∧
      (matP + matNotP) * (matP + matNotP) ≠ matP + matNotP ∧
      ¬ IsBoolMat2 (matP + matNotP) := by
  decide

/-- Second explicit non-commuting idempotent pair witnessing non-closure of `IsBoolMat2` under
matrix addition: `matAnd` and `matP` are both Boolean, fail to commute, and have sum
`matAnd + matP = matNimp` whose square is `0 ≠ matNimp`. -/
theorem matAnd_add_matP_sq_eq_zero_counterexample :
    IsBoolMat2 matAnd ∧ IsBoolMat2 matP ∧
      matAnd * matP ≠ matP * matAnd ∧
      matAnd + matP = matNimp ∧
      (matAnd + matP) * (matAnd + matP) = 0 ∧
      (matAnd + matP) * (matAnd + matP) ≠ matAnd + matP ∧
      ¬ IsBoolMat2 (matAnd + matP) := by
  decide

/-- Consolidated sharp closure and repair theorem on `boolMat2Finset`: `boolMat2Finset` is closed
under matrix transposition and under one-sided matrix multiplication (`A * B ∈ boolMat2Finset ∨
B * A ∈ boolMat2Finset`), whereas `A + B ∈ boolMat2Finset` holds if and only if `A` and `B`
commute (`A * B = B * A`). -/
theorem boolMat2Finset_closure_and_commute_repair :
    (∀ A ∈ boolMat2Finset, A.transpose ∈ boolMat2Finset) ∧
      (∀ A ∈ boolMat2Finset, ∀ B ∈ boolMat2Finset,
        A * B ∈ boolMat2Finset ∨ B * A ∈ boolMat2Finset) ∧
      (∀ A ∈ boolMat2Finset, ∀ B ∈ boolMat2Finset,
        A + B ∈ boolMat2Finset ↔ A * B = B * A) := by
  refine ⟨fun A hA ↦ ?_, fun A hA B hB ↦ ?_, fun A hA B hB ↦ ?_⟩
  · exact mem_boolMat2Finset_iff.mpr ((mem_boolMat2Finset_iff.mp hA).transpose)
  · simp only [mem_boolMat2Finset_iff] at hA hB ⊢
    exact isBoolMat2_mul_or_mul_comm hA hB
  · simp only [mem_boolMat2Finset_iff] at hA hB ⊢
    exact isBoolMat2_add_iff_commute hA hB

end BooleanMatrixDiscrepancies

end Papers.arxiv_2602_06272
