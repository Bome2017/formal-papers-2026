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

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.UnitInterval

/-!
# Propositional Operators, Selectors, and Venn Geometrization

Formalizes the unary, binary, and general $j$-ary Boolean operator spaces, their $\mathbb{Z}_2$
number-string representations, Hamming-weight stratification, the six weight-2 selector vectors and
their addition and shift laws, Tarski's four conjugate implications, and the set-theoretic and
unit-square $[0, 1]^2$ Venn partition geometrization from Pelle Brooke Borgeke,
*"PBNF-transform as a formulation of Propositional Calculus, I"* (`arXiv:2602.06272v1`).

## Main declarations

- **General $j$-ary operator cardinalities and number-string equivalence**: `card_boolOp`,
  `card_unaryBoolOp`, `card_binaryBoolOp`, `card_ternaryBoolOp`, `boolOpNumberString`.
- **Unary and binary number-string equivalences and Boolean ring laws**: `unaryInput`,
  `unaryOpNumberString`, `binaryInput`, `binaryInputZMod2`, `binaryOpNumberString`,
  `binaryZMod2RingEquivVec4`, `binaryOpNumberString_not`, `binaryOpNumberString_and_pointwise`,
  `binaryOpNumberString_xor_pointwise`, `binaryOpNumberString_or_pointwise`,
  `binaryOpNumberString_add_self`, `binaryOpNumberString_mul_self`, `binaryOpNumberString_sq`.
- **Unary and binary propositional operators, classification, and De Morgan operator duality**:
  `uId`, `uZero`, `uNot`, `uOne`, `allUnaryOps`, `allUnaryOps_eq_univ`, `opZero`, `opOne`, `opP`,
  `opNotP`, `opQ`, `opNotQ`, `opAnd`, `opOr`, `opImp`, `opNimp`, `opConv`, `opNconv`, `opNor`,
  `opNand`, `opIff`, `opXor`, `allBinaryOps`, `allBinaryOps_eq_univ`, `ordinaryBinaryOps`,
  `trivialBinaryOps`, `biConstantOps`, `card_ordinaryBinaryOps`, `card_trivialBinaryOps`,
  `card_biConstantOps`, `ordinaryBinaryOps_union_trivialBinaryOps_union_biConstantOps`,
  `binaryOpDual`, `binaryOpDual_binaryOpDual`, `binaryOpDual_opAnd`, `binaryOpDual_opOr`,
  `binaryOpDual_opImp`, `binaryOpDual_opZero`.
- **Hamming-weight stratification**: `vec4HammingWeight`, `vec4HammingWeight_eq_hammingDist_zero`,
  `vec4HammingWeight_add_one`, `vec4HammingWeight_add_even_of_odd`, `opStratum`, `opStratum_zero`,
  `opStratum_one`, `opStratum_two`, `opStratum_three`, `opStratum_four`,
  `opStratum_one_or_three_odd_weight`, `card_opStratum_zero`, `card_opStratum_one`,
  `card_opStratum_two`, `card_opStratum_three`, `card_opStratum_four`.
- **Selectors, sharp addition laws, and selector shifts**: `selectorP`, `selectorQ`,
  `IsSelectorVec`, `allSelectorVecs`, `allSelectorVecs_eq_filter`, `card_allSelectorVecs`,
  `selectorP_add_selectorP_mem`, `selectorP_add_selectorQ`, `selectorP_add_selectorQ_mem_range`,
  `evalOnVec4`, `evalOnVec4_opImp_selectorP_zero_selectorQ_zero`,
  `evalOnVec4_opIff_selectorP_zero_selectorQ_zero`, `evalOnVec4_opImp_selectorP_two_selectorQ_one`,
  `evalOnVec4_opIff_selectorP_two_selectorQ_one`, `evalOnVec4_opImp_selectorP_three_selectorQ_zero`,
  `evalOnVec4_opIff_selectorP_three_selectorQ_zero`,
  `evalOnVec4_opImp_selectorP_three_selectorQ_one`,
  `evalOnVec4_opIff_selectorP_three_selectorQ_one`,
  `selectorP_zero_mul_binaryOpNumberString_opImp`.
- **Tarski's conjugate sentences**: `opInverse`, `opContrapositive`, `opImp_eq_opContrapositive`,
  `opInverse_eq_opConv`, `opIff_eq_opImp_and_opConv`, `opIff_eq_opImp_and_opInverse`,
  `opIff_eq_opContrapositive_and_opConv`, `opIff_eq_opContrapositive_and_opInverse`.
- **Venn partition geometrization on sets and $[0, 1]^2$**: `vennRegion`,
  `pairwise_disjoint_vennRegion`, `iUnion_vennRegion_eq_univ`, `vennUnion`, `vennUnion_injective`,
  `card_map_vennUnion`, `UnitSquare`, `unitSquareEquivUnitIntervalProd`, `unitSquareHalfP`,
  `unitSquareHalfQ`, `vennRegion_unitSquare_nonempty`, `vennUnion_unitSquare_injective`,
  `card_map_vennUnion_unitSquare`.

## Source correspondence

`arXiv:2602.06272v1`:
- **Section 1 (*Introduction: Fundamentals*)**:
  - Church / De Morgan duality $(\land, \lor, \Rightarrow, f) \mapsto (\lor, \land, \not\Leftarrow,
    t)$: `binaryOpDual`, `binaryOpDual_binaryOpDual`, `binaryOpDual_opAnd`, `binaryOpDual_opOr`,
    `binaryOpDual_opImp`, `binaryOpDual_opZero`.
  - Operator number-string map $N(op_{\boldsymbol{x}})$: `unaryOpNumberString`,
    `binaryOpNumberString`, `binaryZMod2RingEquivVec4`.
- **Section 2 (*Operators as arguments for the PBNF-transform*)**:
  - Selectors $p_1, p_2, p_3, p_4$ and $q_1, q_2$, complements, and Equation (2.1):
    `selectorP`, `selectorQ`, `IsSelectorVec`, `allSelectorVecs`, `selectorP_zero_add_one`,
    `selectorP_one_add_one`, `selectorQ_zero_add_one`, `selectorP_add_selectorP_mem`,
    `selectorP_add_selectorQ`.
  - Selector shifts in Equations (2.2)--(2.3): `evalOnVec4` and the four shift pairs on `opImp`
    and `opIff`.
  - Unit-square Venn areas $1, 2, 3, 4$ and $4$ unary / $16$ binary operators:
    `binaryInput`, `vennRegion`, `UnitSquare`, `unitSquareEquivUnitIntervalProd`,
    `card_unaryBoolOp`, `card_binaryBoolOp`.
  - Definition 2.1 operator classification, odd-weight parity (`op_1 ∪ op_3`), Hamming-weight
    strata $op_{\boldsymbol{0}} \ldots op_{\boldsymbol{4}}$, and Table of $\mathcal{OP}$:
    `uId`..`uOne`, `opZero`..`opXor`, `allUnaryOps_eq_univ`, `allBinaryOps_eq_univ`,
    `ordinaryBinaryOps`, `trivialBinaryOps`, `biConstantOps`, `vec4HammingWeight`,
    `vec4HammingWeight_eq_hammingDist_zero`, `opStratum`, `opStratum_one_or_three_odd_weight`,
    `vec4HammingWeight_add_even_of_odd` (following Definition 2.1's Hamming strata and the Section 3
    Principal Family Table, `opZero` models $\iota_0 = 0000$ and `opOne` models $\iota_1 = 1111$,
    whereas the Table of $\mathcal{OP}$ prose row prints `Zero(\iota_1), One(\iota_0)`).
  - Remark 2.2 on Tarski's four conjugate sentences and biconditional factorizations:
    `opInverse`, `opContrapositive`, `opImp_eq_opContrapositive`, `opInverse_eq_opConv`,
    `opIff_eq_opImp_and_opConv`, `opIff_eq_opImp_and_opInverse`,
    `opIff_eq_opContrapositive_and_opConv`, `opIff_eq_opContrapositive_and_opInverse`.
- **Section 3 (*The polynomial families in the House of PBNF*, Remark 3.15)**:
  - Ternary operator count $2^{2^3} = 256$: `card_ternaryBoolOp`.
- **Section 4 (*The Extended Calculus of Statements*)**:
  - Example 4.2 vector calculation $(1100)(1011) = 1000$:
    `selectorP_zero_mul_binaryOpNumberString_opImp`.
  - Definitions 4.3 and 4.4 (partition of unity into $2^j$ Venn regions and $2^{2^j}$ subsets /
    $j$-ary operators): `card_boolOp`, `boolOpNumberString`, `vennRegion`,
    `pairwise_disjoint_vennRegion`, `iUnion_vennRegion_eq_univ`, `vennUnion`,
    `vennUnion_injective`, `card_map_vennUnion`, `vennRegion_unitSquare_nonempty`.
- **Section 5 (*Linearity and proof of the first Polynomial Normal Form Theorem*, Example 5.6)**:
  - Number-string evaluations, $N(\lor) + N(\downarrow) = 1$, $N(op) + N(op) = 0$, and
    $N(op)^2 = N(op)$: `binaryOpNumberString_opZero`..`binaryOpNumberString_opXor`,
    `binaryOpNumberString_opOr_add_opNor`, `binaryOpNumberString_add_self`,
    `binaryOpNumberString_mul_self`, `binaryOpNumberString_sq`.

## Formalization notes

- **Section 2, Equation (2.1) (`arXiv:2602.06272v1`)**: For the 1-based selectors $p_1 = 1100$,
  $p_2 = 0110$, $p_3 = 0011$, $p_4 = 1001$ (`selectorP 0`..`selectorP 3`) and $q_1 = 1010$,
  $q_2 = 0101$ (`selectorQ 0`, `selectorQ 1`), the shorthand subscript formulas $p_i + p_j =
  q_{i+j}$ and $p_i + q_j = p_{i+j}$ do not hold under literal index addition (even modulo $4$ or
  modulo $2$): for instance, $p_2 + q_1 = 0110 + 1010 = 1100 = p_1 \neq p_3 = 0011$
  (`selectorP_one_add_selectorQ_zero_ne_selectorP_two`), while $p_1 + p_2 = 1010 = q_1$ and
  $p_1 + p_4 = 0101 = q_2$ have $1 + 2 \equiv 1 + 4 \pmod 2$ yet distinct $q$-outputs
  (`not_exists_mod2_index_selectorP_add_selectorP`). The intended closure of valid selector sums is
  captured sharply by `selectorP_add_selectorP_mem` (with explicit values
  `selectorP_zero_add_selectorP_one`, `selectorP_zero_add_selectorP_three`,
  `selectorP_one_add_selectorP_two`, `selectorP_two_add_selectorP_three`) and the Klein four-group
  permutation formula `selectorP_add_selectorQ`.
- **Section 2, Equation (2.3) left (`arXiv:2602.06272v1`)**: Evaluating $\Rightarrow$ (`opImp`)
  coordinatewise on $(p_4, q_1) = (1001, 1010)$ (`selectorP 3`, `selectorQ 0`) produces the printed
  bitstring $1110$, which is the number string of disjunction $\lor$ (`opOr`, `1110`) rather than
  converse implication $\Leftarrow$ (`opConv`, `1101`), proved in
  `evalOnVec4_opImp_selectorP_three_selectorQ_zero` (with explicit non-equality counterexample in
  `Papers.«arxiv-2602.06272».Errata`). -/

@[expose] public section

namespace Papers.arxiv_2602_06272

/-! ### General `j`-ary Boolean Operator Cardinalities -/

section Cardinalities

/-- The space `(Fin j → Bool) → Bool` of $j$-ary Boolean operators has cardinality $2^{2^j}$. -/
theorem card_boolOp (j : ℕ) : Fintype.card ((Fin j → Bool) → Bool) = 2 ^ (2 ^ j) := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- There are exactly $4$ unary Boolean operators `Bool → Bool`. -/
theorem card_unaryBoolOp : Fintype.card (Bool → Bool) = 4 := by
  simp only [Fintype.card_fun, Fintype.card_bool]
  norm_num

/-- There are exactly $16$ binary Boolean operators `Bool → Bool → Bool`. -/
theorem card_binaryBoolOp : Fintype.card (Bool → Bool → Bool) = 16 := by
  simp only [Fintype.card_fun, Fintype.card_bool]
  norm_num

/-- There are exactly $256$ ternary Boolean operators `Bool → Bool → Bool → Bool`. -/
theorem card_ternaryBoolOp : Fintype.card (Bool → Bool → Bool → Bool) = 256 := by
  simp only [Fintype.card_fun, Fintype.card_bool]
  norm_num

/-- Canonical equivalence `((Fin j → Bool) → Bool) ≃ (Fin (2 ^ j) → ZMod 2)` encoding a $j$-ary
Boolean operator as its $2^j$-place `ZMod 2` number string. -/
noncomputable def boolOpNumberString (j : ℕ) : ((Fin j → Bool) → Bool) ≃ (Fin (2 ^ j) → ZMod 2) :=
  Equiv.arrowCongr
    (Fintype.equivFinOfCardEq
      (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]))
    BooleanFunction.boolEquivZMod2

lemma boolOpNumberString_def (j : ℕ) :
    boolOpNumberString j =
      Equiv.arrowCongr
        (Fintype.equivFinOfCardEq
          (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]))
        BooleanFunction.boolEquivZMod2 := rfl

@[simp, grind =] lemma boolOpNumberString_apply (j : ℕ)
    (f : (Fin j → Bool) → Bool) (k : Fin (2 ^ j)) :
    boolOpNumberString j f k =
      BooleanFunction.boolEquivZMod2
        (f ((Fintype.equivFinOfCardEq
          (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).symm k)) :=
  rfl

@[simp, grind =] lemma boolOpNumberString_symm_apply (j : ℕ)
    (v : Fin (2 ^ j) → ZMod 2) (b : Fin j → Bool) :
    (boolOpNumberString j).symm v b =
      BooleanFunction.boolEquivZMod2.symm
        (v (Fintype.equivFinOfCardEq
          (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]) b)) :=
  rfl

end Cardinalities

/-! ### Unary and Binary Number-String Equivalences and Boolean Ring Structure -/

section NumberStrings

private lemma zmod2_beq_one_zero : ((0 : ZMod 2) == 1) = false := by decide

private lemma zmod2_ite_eq_one_self (z : ZMod 2) : (if z = 1 then (1 : ZMod 2) else 0) = z :=
  (show ∀ w : ZMod 2, (if w = 1 then (1 : ZMod 2) else 0) = w by decide) z

/-- Enumeration `Fin 2 ≃ Bool` of unary truth inputs sending `0 ↦ true` and `1 ↦ false`. -/
def unaryInput : Fin 2 ≃ Bool where
  toFun := ![true, false]
  invFun b := if b then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv b := by cases b <;> rfl

lemma unaryInput_def :
    unaryInput = ⟨![true, false], fun b ↦ if b then 0 else 1,
      fun k ↦ by fin_cases k <;> rfl, fun b ↦ by cases b <;> rfl⟩ := rfl

@[simp, grind =] lemma unaryInput_zero : unaryInput 0 = true := rfl
@[simp, grind =] lemma unaryInput_one : unaryInput 1 = false := rfl
@[simp, grind =] lemma unaryInput_symm_true : unaryInput.symm true = 0 := rfl
@[simp, grind =] lemma unaryInput_symm_false : unaryInput.symm false = 1 := rfl

/-- Number-string equivalence `(Bool → Bool) ≃ (Fin 2 → ZMod 2)` encoding a unary Boolean operator
by its values on `true` and `false` in `ZMod 2`. -/
def unaryOpNumberString : (Bool → Bool) ≃ (Fin 2 → ZMod 2) where
  toFun u k := BooleanFunction.boolEquivZMod2 (u (unaryInput k))
  invFun v b := BooleanFunction.boolEquivZMod2.symm (v (unaryInput.symm b))
  left_inv u := by
    ext b
    dsimp only
    rw [Equiv.symm_apply_apply, unaryInput.apply_symm_apply]
  right_inv v := by
    ext k
    dsimp only
    rw [Equiv.apply_symm_apply, unaryInput.symm_apply_apply]

lemma unaryOpNumberString_def :
    unaryOpNumberString.toFun = (fun u k ↦ BooleanFunction.boolEquivZMod2 (u (unaryInput k))) ∧
      unaryOpNumberString.invFun =
        fun v b ↦ BooleanFunction.boolEquivZMod2.symm (v (unaryInput.symm b)) :=
  ⟨rfl, rfl⟩

@[simp, grind =] lemma unaryOpNumberString_apply (u : Bool → Bool) (k : Fin 2) :
    unaryOpNumberString u k = BooleanFunction.boolEquivZMod2 (u (unaryInput k)) := rfl

@[simp, grind =] lemma unaryOpNumberString_symm_apply (v : Fin 2 → ZMod 2) (b : Bool) :
    unaryOpNumberString.symm v b =
      BooleanFunction.boolEquivZMod2.symm (v (unaryInput.symm b)) := rfl

/-- Enumeration `Fin 4 ≃ Bool × Bool` of binary truth-value pairs ordered as
`(true, true)`, `(true, false)`, `(false, true)`, `(false, false)`, matching Venn areas 1, 2, 3,
and 4. -/
def binaryInput : Fin 4 ≃ Bool × Bool where
  toFun := ![(true, true), (true, false), (false, true), (false, false)]
  invFun p := match p with
    | (true, true) => 0
    | (true, false) => 1
    | (false, true) => 2
    | (false, false) => 3
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl

lemma binaryInput_def :
    binaryInput.toFun = ![(true, true), (true, false), (false, true), (false, false)] ∧
      binaryInput.invFun = fun p ↦ match p with
        | (true, true) => 0
        | (true, false) => 1
        | (false, true) => 2
        | (false, false) => 3 :=
  ⟨rfl, rfl⟩

@[simp, grind =] lemma binaryInput_zero : binaryInput 0 = (true, true) := rfl
@[simp, grind =] lemma binaryInput_one : binaryInput 1 = (true, false) := rfl
@[simp, grind =] lemma binaryInput_two : binaryInput 2 = (false, true) := rfl
@[simp, grind =] lemma binaryInput_three : binaryInput 3 = (false, false) := rfl
@[simp, grind =] lemma binaryInput_symm_true_true : binaryInput.symm (true, true) = 0 := rfl
@[simp, grind =] lemma binaryInput_symm_true_false : binaryInput.symm (true, false) = 1 := rfl
@[simp, grind =] lemma binaryInput_symm_false_true : binaryInput.symm (false, true) = 2 := rfl
@[simp, grind =] lemma binaryInput_symm_false_false : binaryInput.symm (false, false) = 3 := rfl

/-- Enumeration `Fin 4 ≃ (Fin 2 → ZMod 2)` sending `0 ↦ ![1, 1]`, `1 ↦ ![1, 0]`, `2 ↦ ![0, 1]`,
and `3 ↦ ![0, 0]`. -/
def binaryInputZMod2 : Fin 4 ≃ (Fin 2 → ZMod 2) where
  toFun k := ![BooleanFunction.boolEquivZMod2 (binaryInput k).1,
    BooleanFunction.boolEquivZMod2 (binaryInput k).2]
  invFun x := binaryInput.symm (BooleanFunction.boolEquivZMod2.symm (x 0),
    BooleanFunction.boolEquivZMod2.symm (x 1))
  left_inv k := by
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Prod.mk.eta]
    exact binaryInput.left_inv k
  right_inv x := by
    ext i
    dsimp only
    rw [binaryInput.apply_symm_apply]
    fin_cases i
    · simpa using zmod2_ite_eq_one_self (x 0)
    · simpa using zmod2_ite_eq_one_self (x 1)

lemma binaryInputZMod2_def (k : Fin 4) :
    binaryInputZMod2 k = ![BooleanFunction.boolEquivZMod2 (binaryInput k).1,
      BooleanFunction.boolEquivZMod2 (binaryInput k).2] := rfl

/-- First coordinate of `binaryInputZMod2 k`, encoding `(binaryInput k).1` in `ZMod 2`. -/
lemma binaryInputZMod2_apply_zero (k : Fin 4) :
    binaryInputZMod2 k 0 = BooleanFunction.boolEquivZMod2 (binaryInput k).1 := rfl

/-- Second coordinate of `binaryInputZMod2 k`, encoding `(binaryInput k).2` in `ZMod 2`. -/
lemma binaryInputZMod2_apply_one (k : Fin 4) :
    binaryInputZMod2 k 1 = BooleanFunction.boolEquivZMod2 (binaryInput k).2 := rfl

@[simp, grind =] lemma binaryInputZMod2_zero : binaryInputZMod2 0 = ![1, 1] := by
  ext i; fin_cases i <;> simp [binaryInputZMod2_def]

@[simp, grind =] lemma binaryInputZMod2_one : binaryInputZMod2 1 = ![1, 0] := by
  ext i; fin_cases i <;> simp [binaryInputZMod2_def]

@[simp, grind =] lemma binaryInputZMod2_two : binaryInputZMod2 2 = ![0, 1] := by
  ext i; fin_cases i <;> simp [binaryInputZMod2_def]

@[simp, grind =] lemma binaryInputZMod2_three : binaryInputZMod2 3 = ![0, 0] := by
  ext i; fin_cases i <;> simp [binaryInputZMod2_def]

/-- Number-string equivalence `N : (Bool → Bool → Bool) ≃ (Fin 4 → ZMod 2)` encoding a binary
Boolean operator as its 4-place vector in `ZMod 2` along `binaryInput`. -/
def binaryOpNumberString : (Bool → Bool → Bool) ≃ (Fin 4 → ZMod 2) where
  toFun op k := BooleanFunction.boolEquivZMod2 (op (binaryInput k).1 (binaryInput k).2)
  invFun v a b := BooleanFunction.boolEquivZMod2.symm (v (binaryInput.symm (a, b)))
  left_inv op := by
    ext a b
    dsimp only
    rw [Equiv.symm_apply_apply, binaryInput.apply_symm_apply]
  right_inv v := by
    ext k
    dsimp only
    rw [Equiv.apply_symm_apply, Prod.mk.eta, binaryInput.symm_apply_apply]

lemma binaryOpNumberString_def :
    binaryOpNumberString.toFun =
        (fun op k ↦ BooleanFunction.boolEquivZMod2 (op (binaryInput k).1 (binaryInput k).2)) ∧
      binaryOpNumberString.invFun =
        fun v a b ↦ BooleanFunction.boolEquivZMod2.symm (v (binaryInput.symm (a, b))) :=
  ⟨rfl, rfl⟩

@[simp, grind =] lemma binaryOpNumberString_apply (op : Bool → Bool → Bool) (k : Fin 4) :
    binaryOpNumberString op k =
      BooleanFunction.boolEquivZMod2 (op (binaryInput k).1 (binaryInput k).2) := rfl

@[simp, grind =] lemma binaryOpNumberString_symm_apply (v : Fin 4 → ZMod 2) (a b : Bool) :
    binaryOpNumberString.symm v a b =
      BooleanFunction.boolEquivZMod2.symm (v (binaryInput.symm (a, b))) := rfl

/-- Ring isomorphism `((Fin 2 → ZMod 2) → ZMod 2) ≃+* (Fin 4 → ZMod 2)` evaluating a two-variable
`ZMod 2` function along `binaryInputZMod2`. -/
def binaryZMod2RingEquivVec4 : ((Fin 2 → ZMod 2) → ZMod 2) ≃+* (Fin 4 → ZMod 2) where
  toFun F k := F (binaryInputZMod2 k)
  invFun v x := v (binaryInputZMod2.symm x)
  left_inv F := by
    ext x
    dsimp only
    rw [binaryInputZMod2.apply_symm_apply]
  right_inv v := by
    ext k
    dsimp only
    rw [binaryInputZMod2.symm_apply_apply]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma binaryZMod2RingEquivVec4_def :
    binaryZMod2RingEquivVec4.toFun = (fun F k ↦ F (binaryInputZMod2 k)) ∧
      binaryZMod2RingEquivVec4.invFun = fun v x ↦ v (binaryInputZMod2.symm x) :=
  ⟨rfl, rfl⟩

@[simp, grind =] lemma binaryZMod2RingEquivVec4_apply
    (F : (Fin 2 → ZMod 2) → ZMod 2) (k : Fin 4) :
    binaryZMod2RingEquivVec4 F k = F (binaryInputZMod2 k) := rfl

@[simp, grind =] lemma binaryZMod2RingEquivVec4_symm_apply
    (v : Fin 4 → ZMod 2) (x : Fin 2 → ZMod 2) :
    binaryZMod2RingEquivVec4.symm v x = v (binaryInputZMod2.symm x) := rfl

/-- Pointwise Boolean negation shifts `binaryOpNumberString` by `1` in `Fin 4 → ZMod 2`. -/
theorem binaryOpNumberString_not (op : Bool → Bool → Bool) :
    binaryOpNumberString (fun a b ↦ !(op a b)) = binaryOpNumberString op + 1 := by
  ext k
  simp only [binaryOpNumberString_apply, Pi.add_apply, Pi.one_apply,
    BooleanFunction.boolEquivZMod2_not]

/-- Pointwise conjunction corresponds to coordinatewise multiplication of number strings. -/
theorem binaryOpNumberString_and_pointwise (op₁ op₂ : Bool → Bool → Bool) :
    binaryOpNumberString (fun a b ↦ op₁ a b && op₂ a b) =
      binaryOpNumberString op₁ * binaryOpNumberString op₂ := by
  ext k
  simp only [binaryOpNumberString_apply, Pi.mul_apply, BooleanFunction.boolEquivZMod2_and]

/-- Pointwise exclusive-or corresponds to coordinatewise addition of number strings in
`Fin 4 → ZMod 2`. -/
theorem binaryOpNumberString_xor_pointwise (op₁ op₂ : Bool → Bool → Bool) :
    binaryOpNumberString (fun a b ↦ op₁ a b ^^ op₂ a b) =
      binaryOpNumberString op₁ + binaryOpNumberString op₂ := by
  ext k
  simp only [binaryOpNumberString_apply, Pi.add_apply, BooleanFunction.boolEquivZMod2_xor]

/-- Pointwise disjunction corresponds to `N(op₁) * N(op₂) + N(op₁) + N(op₂)`. -/
theorem binaryOpNumberString_or_pointwise (op₁ op₂ : Bool → Bool → Bool) :
    binaryOpNumberString (fun a b ↦ op₁ a b || op₂ a b) =
      binaryOpNumberString op₁ * binaryOpNumberString op₂ +
        binaryOpNumberString op₁ + binaryOpNumberString op₂ := by
  ext k
  simp only [binaryOpNumberString_apply, Pi.add_apply, Pi.mul_apply,
    BooleanFunction.boolEquivZMod2_or]

/-- Adding any operator number string to itself in `Fin 4 → ZMod 2` yields `0`. -/
@[simp, grind =] theorem binaryOpNumberString_add_self (op : Bool → Bool → Bool) :
    binaryOpNumberString op + binaryOpNumberString op = 0 := by
  ext k
  exact (show ∀ z : ZMod 2, z + z = 0 by decide) (binaryOpNumberString op k)

/-- Multiplying any operator number string by itself coordinatewise yields itself. -/
@[simp, grind =] theorem binaryOpNumberString_mul_self (op : Bool → Bool → Bool) :
    binaryOpNumberString op * binaryOpNumberString op = binaryOpNumberString op := by
  ext k
  exact (show ∀ z : ZMod 2, z * z = z by decide) (binaryOpNumberString op k)

/-- Every operator number string is idempotent: `binaryOpNumberString op ^ 2` equals itself. -/
@[simp, grind =] theorem binaryOpNumberString_sq (op : Bool → Bool → Bool) :
    binaryOpNumberString op ^ 2 = binaryOpNumberString op := by
  rw [sq, binaryOpNumberString_mul_self]

end NumberStrings

/-! ### The 4 Unary Operators, All 16 Binary Operators, and De Morgan Operator Duality -/

section ConcreteOperators

/-- Unary identity operator `Bool → Bool` (`a ↦ a`). -/
def uId : Bool → Bool := id
lemma uId_def : uId = id := rfl
@[simp, grind =] lemma uId_apply (a : Bool) : uId a = a := rfl

/-- Unary constant-false operator `Bool → Bool` (`_ ↦ false`). -/
def uZero : Bool → Bool := fun _ ↦ false
lemma uZero_def : uZero = fun _ ↦ false := rfl
@[simp, grind =] lemma uZero_apply (a : Bool) : uZero a = false := rfl

/-- Unary negation operator `Bool → Bool` (`a ↦ !a`). -/
def uNot : Bool → Bool := not
lemma uNot_def : uNot = not := rfl
@[simp, grind =] lemma uNot_apply (a : Bool) : uNot a = !a := rfl

/-- Unary constant-true operator `Bool → Bool` (`_ ↦ true`). -/
def uOne : Bool → Bool := fun _ ↦ true
lemma uOne_def : uOne = fun _ ↦ true := rfl
@[simp, grind =] lemma uOne_apply (a : Bool) : uOne a = true := rfl

/-- The finset of all four unary Boolean operators `{uId, uZero, uNot, uOne}`. -/
def allUnaryOps : Finset (Bool → Bool) := {uId, uZero, uNot, uOne}
lemma allUnaryOps_def : allUnaryOps = {uId, uZero, uNot, uOne} := rfl

/-- The four unary operators `uId`, `uZero`, `uNot`, `uOne` exhaust `Bool → Bool`. -/
theorem allUnaryOps_eq_univ :
    ({uId, uZero, uNot, uOne} : Finset (Bool → Bool)) = Finset.univ := by
  ext u
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
  rcases ht : u true with _ | _ <;> rcases hf : u false with _ | _
  · right; left; ext b; cases b <;> assumption
  · right; right; left; ext b; cases b <;> assumption
  · left; ext b; cases b <;> assumption
  · right; right; right; ext b; cases b <;> assumption

/-- Number string of `uId`: `![1, 0]`. -/
@[simp, grind =] theorem unaryOpNumberString_uId : unaryOpNumberString uId = ![1, 0] := by
  ext k; fin_cases k <;> rfl

/-- Number string of `uZero`: `![0, 0]`. -/
@[simp, grind =] theorem unaryOpNumberString_uZero : unaryOpNumberString uZero = ![0, 0] := by
  ext k; fin_cases k <;> rfl

/-- Number string of `uNot`: `![0, 1]`. -/
@[simp, grind =] theorem unaryOpNumberString_uNot : unaryOpNumberString uNot = ![0, 1] := by
  ext k; fin_cases k <;> rfl

/-- Number string of `uOne`: `![1, 1]`. -/
@[simp, grind =] theorem unaryOpNumberString_uOne : unaryOpNumberString uOne = ![1, 1] := by
  ext k; fin_cases k <;> rfl

/-- Trivial contradiction operator $\iota_0$: constant `false`. -/
def opZero : Bool → Bool → Bool := fun _ _ ↦ false
lemma opZero_def : opZero = fun _ _ ↦ false := rfl
@[simp, grind =] lemma opZero_apply (a b : Bool) : opZero a b = false := rfl

/-- Trivial tautology operator $\iota_1$: constant `true`. -/
def opOne : Bool → Bool → Bool := fun _ _ ↦ true
lemma opOne_def : opOne = fun _ _ ↦ true := rfl
@[simp, grind =] lemma opOne_apply (a b : Bool) : opOne a b = true := rfl

/-- First-projection selector operator $p$: `(a, b) ↦ a`. -/
def opP : Bool → Bool → Bool := fun a _ ↦ a
lemma opP_def : opP = fun a _ ↦ a := rfl
@[simp, grind =] lemma opP_apply (a b : Bool) : opP a b = a := rfl

/-- Negated first-projection selector operator $p'$: `(a, b) ↦ !a`. -/
def opNotP : Bool → Bool → Bool := fun a _ ↦ !a
lemma opNotP_def : opNotP = fun a _ ↦ !a := rfl
@[simp, grind =] lemma opNotP_apply (a b : Bool) : opNotP a b = !a := rfl

/-- Second-projection selector operator $q$: `(a, b) ↦ b`. -/
def opQ : Bool → Bool → Bool := fun _ b ↦ b
lemma opQ_def : opQ = fun _ b ↦ b := rfl
@[simp, grind =] lemma opQ_apply (a b : Bool) : opQ a b = b := rfl

/-- Negated second-projection selector operator $q'$: `(a, b) ↦ !b`. -/
def opNotQ : Bool → Bool → Bool := fun _ b ↦ !b
lemma opNotQ_def : opNotQ = fun _ b ↦ !b := rfl
@[simp, grind =] lemma opNotQ_apply (a b : Bool) : opNotQ a b = !b := rfl

/-- Binary conjunction operator $\land$: `(a, b) ↦ a && b`. -/
def opAnd : Bool → Bool → Bool := fun a b ↦ a && b
lemma opAnd_def : opAnd = fun a b ↦ a && b := rfl
@[simp, grind =] lemma opAnd_apply (a b : Bool) : opAnd a b = (a && b) := rfl

/-- Binary disjunction operator $\lor$: `(a, b) ↦ a || b`. -/
def opOr : Bool → Bool → Bool := fun a b ↦ a || b
lemma opOr_def : opOr = fun a b ↦ a || b := rfl
@[simp, grind =] lemma opOr_apply (a b : Bool) : opOr a b = (a || b) := rfl

/-- Material conditional operator $\Rightarrow$: `(a, b) ↦ !a || b`. -/
def opImp : Bool → Bool → Bool := fun a b ↦ !a || b
lemma opImp_def : opImp = fun a b ↦ !a || b := rfl
@[simp, grind =] lemma opImp_apply (a b : Bool) : opImp a b = (!a || b) := rfl

/-- Non-implication operator $\not\Rightarrow$: `(a, b) ↦ a && !b`. -/
def opNimp : Bool → Bool → Bool := fun a b ↦ a && !b
lemma opNimp_def : opNimp = fun a b ↦ a && !b := rfl
@[simp, grind =] lemma opNimp_apply (a b : Bool) : opNimp a b = (a && !b) := rfl

/-- Converse conditional operator $\Leftarrow$: `(a, b) ↦ a || !b`. -/
def opConv : Bool → Bool → Bool := fun a b ↦ a || !b
lemma opConv_def : opConv = fun a b ↦ a || !b := rfl
@[simp, grind =] lemma opConv_apply (a b : Bool) : opConv a b = (a || !b) := rfl

/-- Converse non-implication operator $\not\Leftarrow$: `(a, b) ↦ !a && b`. -/
def opNconv : Bool → Bool → Bool := fun a b ↦ !a && b
lemma opNconv_def : opNconv = fun a b ↦ !a && b := rfl
@[simp, grind =] lemma opNconv_apply (a b : Bool) : opNconv a b = (!a && b) := rfl

/-- Joint denial (Peirce arrow / NOR) operator $\downarrow$: `(a, b) ↦ !(a || b)`. -/
def opNor : Bool → Bool → Bool := fun a b ↦ !(a || b)
lemma opNor_def : opNor = fun a b ↦ !(a || b) := rfl
@[simp, grind =] lemma opNor_apply (a b : Bool) : opNor a b = !(a || b) := rfl

/-- Alternative denial (Sheffer stroke / NAND) operator $\uparrow$: `(a, b) ↦ !(a && b)`. -/
def opNand : Bool → Bool → Bool := fun a b ↦ !(a && b)
lemma opNand_def : opNand = fun a b ↦ !(a && b) := rfl
@[simp, grind =] lemma opNand_apply (a b : Bool) : opNand a b = !(a && b) := rfl

/-- Biconditional operator $\Leftrightarrow$: `(a, b) ↦ (a == b)`. -/
def opIff : Bool → Bool → Bool := fun a b ↦ a == b
lemma opIff_def : opIff = fun a b ↦ a == b := rfl
@[simp, grind =] lemma opIff_apply (a b : Bool) : opIff a b = (a == b) := rfl

/-- Exclusive disjunction (XOR) operator $|$: `(a, b) ↦ (a ^^ b)`. -/
def opXor : Bool → Bool → Bool := fun a b ↦ a ^^ b
lemma opXor_def : opXor = fun a b ↦ a ^^ b := rfl
@[simp, grind =] lemma opXor_apply (a b : Bool) : opXor a b = (a ^^ b) := rfl

/-- Number string of `opZero`: `![0, 0, 0, 0]`. -/
@[simp, grind =] theorem binaryOpNumberString_opZero :
    binaryOpNumberString opZero = ![0, 0, 0, 0] := by ext k; fin_cases k <;> rfl

/-- Number string of `opOne`: `![1, 1, 1, 1]`. -/
@[simp, grind =] theorem binaryOpNumberString_opOne :
    binaryOpNumberString opOne = ![1, 1, 1, 1] := by ext k; fin_cases k <;> rfl

/-- Number string of `opP`: `![1, 1, 0, 0]`. -/
@[simp, grind =] theorem binaryOpNumberString_opP : binaryOpNumberString opP = ![1, 1, 0, 0] := by
  ext k; fin_cases k <;> rfl

/-- Number string of `opNotP`: `![0, 0, 1, 1]`. -/
@[simp, grind =] theorem binaryOpNumberString_opNotP :
    binaryOpNumberString opNotP = ![0, 0, 1, 1] := by ext k; fin_cases k <;> rfl

/-- Number string of `opQ`: `![1, 0, 1, 0]`. -/
@[simp, grind =] theorem binaryOpNumberString_opQ : binaryOpNumberString opQ = ![1, 0, 1, 0] := by
  ext k; fin_cases k <;> rfl

/-- Number string of `opNotQ`: `![0, 1, 0, 1]`. -/
@[simp, grind =] theorem binaryOpNumberString_opNotQ :
    binaryOpNumberString opNotQ = ![0, 1, 0, 1] := by ext k; fin_cases k <;> rfl

/-- Number string of `opAnd`: `![1, 0, 0, 0]`. -/
@[simp, grind =] theorem binaryOpNumberString_opAnd :
    binaryOpNumberString opAnd = ![1, 0, 0, 0] := by ext k; fin_cases k <;> rfl

/-- Number string of `opOr`: `![1, 1, 1, 0]`. -/
@[simp, grind =] theorem binaryOpNumberString_opOr :
    binaryOpNumberString opOr = ![1, 1, 1, 0] := by ext k; fin_cases k <;> rfl

/-- Number string of `opImp`: `![1, 0, 1, 1]`. -/
@[simp, grind =] theorem binaryOpNumberString_opImp :
    binaryOpNumberString opImp = ![1, 0, 1, 1] := by ext k; fin_cases k <;> rfl

/-- Number string of `opNimp`: `![0, 1, 0, 0]`. -/
@[simp, grind =] theorem binaryOpNumberString_opNimp :
    binaryOpNumberString opNimp = ![0, 1, 0, 0] := by ext k; fin_cases k <;> rfl

/-- Number string of `opConv`: `![1, 1, 0, 1]`. -/
@[simp, grind =] theorem binaryOpNumberString_opConv :
    binaryOpNumberString opConv = ![1, 1, 0, 1] := by ext k; fin_cases k <;> rfl

/-- Number string of `opNconv`: `![0, 0, 1, 0]`. -/
@[simp, grind =] theorem binaryOpNumberString_opNconv :
    binaryOpNumberString opNconv = ![0, 0, 1, 0] := by ext k; fin_cases k <;> rfl

/-- Number string of `opNor`: `![0, 0, 0, 1]`. -/
@[simp, grind =] theorem binaryOpNumberString_opNor :
    binaryOpNumberString opNor = ![0, 0, 0, 1] := by ext k; fin_cases k <;> rfl

/-- Number string of `opNand`: `![0, 1, 1, 1]`. -/
@[simp, grind =] theorem binaryOpNumberString_opNand :
    binaryOpNumberString opNand = ![0, 1, 1, 1] := by ext k; fin_cases k <;> rfl

/-- Number string of `opIff`: `![1, 0, 0, 1]`. -/
@[simp, grind =] theorem binaryOpNumberString_opIff :
    binaryOpNumberString opIff = ![1, 0, 0, 1] := by ext k; fin_cases k <;> rfl

/-- Number string of `opXor`: `![0, 1, 1, 0]`. -/
@[simp, grind =] theorem binaryOpNumberString_opXor :
    binaryOpNumberString opXor = ![0, 1, 1, 0] := by ext k; fin_cases k <;> rfl

/-- Disjunction and joint denial have complementary number strings summing to `1` (`1111`). -/
theorem binaryOpNumberString_opOr_add_opNor :
    binaryOpNumberString opOr + binaryOpNumberString opNor = 1 := by
  rw [binaryOpNumberString_opOr, binaryOpNumberString_opNor]
  ext k
  fin_cases k <;> decide

/-- The finset of all sixteen named binary Boolean operators. -/
def allBinaryOps : Finset (Bool → Bool → Bool) :=
  {opZero, opOne, opP, opNotP, opQ, opNotQ, opAnd, opOr,
    opImp, opNimp, opConv, opNconv, opNor, opNand, opIff, opXor}

lemma allBinaryOps_def :
    allBinaryOps =
      {opZero, opOne, opP, opNotP, opQ, opNotQ, opAnd, opOr,
        opImp, opNimp, opConv, opNconv, opNor, opNand, opIff, opXor} := rfl

private lemma binaryOp_eq_of_vals {op₁ op₂ : Bool → Bool → Bool}
    (h11 : op₁ true true = op₂ true true) (h10 : op₁ true false = op₂ true false)
    (h01 : op₁ false true = op₂ false true) (h00 : op₁ false false = op₂ false false) :
    op₁ = op₂ := by
  ext a b
  cases a <;> cases b <;> assumption

private lemma binaryOp_cases (op : Bool → Bool → Bool) :
    op = opZero ∨ op = opOne ∨ op = opP ∨ op = opNotP ∨ op = opQ ∨ op = opNotQ ∨
      op = opAnd ∨ op = opOr ∨ op = opImp ∨ op = opNimp ∨ op = opConv ∨ op = opNconv ∨
      op = opNor ∨ op = opNand ∨ op = opIff ∨ op = opXor := by
  rcases h11 : op true true with _ | _ <;>
    rcases h10 : op true false with _ | _ <;>
    rcases h01 : op false true with _ | _ <;>
    rcases h00 : op false false with _ | _ <;>
    repeat (first
      | exact binaryOp_eq_of_vals h11 h10 h01 h00
      | exact Or.inl (binaryOp_eq_of_vals h11 h10 h01 h00)
      | right)

/-- The sixteen named binary operators exhaust `Bool → Bool → Bool`. -/
theorem allBinaryOps_eq_univ : allBinaryOps = Finset.univ := by
  ext op
  simp only [allBinaryOps_def, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
  exact binaryOp_cases op

/-- `allBinaryOps` has cardinality `16`. -/
theorem card_allBinaryOps : allBinaryOps.card = 16 := by
  rw [allBinaryOps_eq_univ, Finset.card_univ, card_binaryBoolOp]

/-- The ten ordinary binary connectives in Definition 2.1:
`{opAnd, opOr, opImp, opNimp, opConv, opNconv, opIff, opXor, opNor, opNand}`. -/
def ordinaryBinaryOps : Finset (Bool → Bool → Bool) :=
  {opAnd, opOr, opImp, opNimp, opConv, opNconv, opIff, opXor, opNor, opNand}

lemma ordinaryBinaryOps_def :
    ordinaryBinaryOps =
      {opAnd, opOr, opImp, opNimp, opConv, opNconv, opIff, opXor, opNor, opNand} := rfl

/-- The two trivial (constant) binary operators in Definition 2.1: `{opZero, opOne}`. -/
def trivialBinaryOps : Finset (Bool → Bool → Bool) := {opZero, opOne}

lemma trivialBinaryOps_def : trivialBinaryOps = {opZero, opOne} := rfl

/-- The four bi-constant (selector/projection) operators in Definition 2.1:
`{opP, opNotP, opQ, opNotQ}`. -/
def biConstantOps : Finset (Bool → Bool → Bool) := {opP, opNotP, opQ, opNotQ}

lemma biConstantOps_def : biConstantOps = {opP, opNotP, opQ, opNotQ} := rfl

private lemma card_image_binaryOpNumberString (S : Finset (Bool → Bool → Bool)) :
    S.card = (S.image binaryOpNumberString).card :=
  (Finset.card_image_of_injective S binaryOpNumberString.injective).symm

private lemma image_ordinaryBinaryOps :
    ordinaryBinaryOps.image binaryOpNumberString =
      {![1, 0, 0, 0], ![1, 1, 1, 0], ![1, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 1],
        ![0, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 0, 0, 1], ![0, 1, 1, 1]} := by
  rw [ordinaryBinaryOps_def]
  simp only [Finset.image_insert, Finset.image_singleton, binaryOpNumberString_opAnd,
    binaryOpNumberString_opOr, binaryOpNumberString_opImp, binaryOpNumberString_opNimp,
    binaryOpNumberString_opConv, binaryOpNumberString_opNconv, binaryOpNumberString_opIff,
    binaryOpNumberString_opXor, binaryOpNumberString_opNor, binaryOpNumberString_opNand]

private lemma image_trivialBinaryOps :
    trivialBinaryOps.image binaryOpNumberString = {![0, 0, 0, 0], ![1, 1, 1, 1]} := by
  rw [trivialBinaryOps_def]
  simp only [Finset.image_insert, Finset.image_singleton, binaryOpNumberString_opZero,
    binaryOpNumberString_opOne]

private lemma image_biConstantOps :
    biConstantOps.image binaryOpNumberString =
      {![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]} := by
  rw [biConstantOps_def]
  simp only [Finset.image_insert, Finset.image_singleton, binaryOpNumberString_opP,
    binaryOpNumberString_opNotP, binaryOpNumberString_opQ, binaryOpNumberString_opNotQ]

/-- `ordinaryBinaryOps` has cardinality `10`. -/
theorem card_ordinaryBinaryOps : ordinaryBinaryOps.card = 10 := by
  rw [card_image_binaryOpNumberString, image_ordinaryBinaryOps]; decide

/-- `trivialBinaryOps` has cardinality `2`. -/
theorem card_trivialBinaryOps : trivialBinaryOps.card = 2 := by
  rw [card_image_binaryOpNumberString, image_trivialBinaryOps]; decide

/-- `biConstantOps` has cardinality `4`. -/
theorem card_biConstantOps : biConstantOps.card = 4 := by
  rw [card_image_binaryOpNumberString, image_biConstantOps]; decide

/-- `ordinaryBinaryOps`, `trivialBinaryOps`, and `biConstantOps` cover `allBinaryOps`. -/
theorem ordinaryBinaryOps_union_trivialBinaryOps_union_biConstantOps :
    ordinaryBinaryOps ∪ trivialBinaryOps ∪ biConstantOps = allBinaryOps := by
  ext op
  simp only [ordinaryBinaryOps_def, trivialBinaryOps_def, biConstantOps_def, allBinaryOps_def,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma disjoint_of_image_binaryOpNumberString {S T : Finset (Bool → Bool → Bool)}
    (h : Disjoint (S.image binaryOpNumberString) (T.image binaryOpNumberString)) :
    Disjoint S T :=
  Finset.disjoint_left.mpr fun _ hS hT ↦
    Finset.disjoint_left.mp h
      (Finset.mem_image_of_mem _ hS) (Finset.mem_image_of_mem _ hT)

/-- `ordinaryBinaryOps` and `trivialBinaryOps` are disjoint. -/
theorem disjoint_ordinaryBinaryOps_trivialBinaryOps :
    Disjoint ordinaryBinaryOps trivialBinaryOps := by
  refine disjoint_of_image_binaryOpNumberString ?_
  rw [image_ordinaryBinaryOps, image_trivialBinaryOps]; decide

/-- `ordinaryBinaryOps` and `biConstantOps` are disjoint. -/
theorem disjoint_ordinaryBinaryOps_biConstantOps :
    Disjoint ordinaryBinaryOps biConstantOps := by
  refine disjoint_of_image_binaryOpNumberString ?_
  rw [image_ordinaryBinaryOps, image_biConstantOps]; decide

/-- `trivialBinaryOps` and `biConstantOps` are disjoint. -/
theorem disjoint_trivialBinaryOps_biConstantOps :
    Disjoint trivialBinaryOps biConstantOps := by
  refine disjoint_of_image_binaryOpNumberString ?_
  rw [image_trivialBinaryOps, image_biConstantOps]; decide

/-- Church / De Morgan operator-space dual of a binary Boolean operator:
`binaryOpDual op a b = !(op (!a) (!b))`. -/
def binaryOpDual (op : Bool → Bool → Bool) (a b : Bool) : Bool := !(op (!a) (!b))

lemma binaryOpDual_def (op : Bool → Bool → Bool) (a b : Bool) :
    binaryOpDual op a b = !(op (!a) (!b)) := rfl

@[simp, grind =] lemma binaryOpDual_apply (op : Bool → Bool → Bool) (a b : Bool) :
    binaryOpDual op a b = !(op (!a) (!b)) := rfl

/-- `binaryOpDual` is an involution on `Bool → Bool → Bool`. -/
@[simp, grind =] theorem binaryOpDual_binaryOpDual (op : Bool → Bool → Bool) :
    binaryOpDual (binaryOpDual op) = op := by
  ext a b
  simp

private lemma binaryOpDual_eq {op₁ op₂ : Bool → Bool → Bool}
    (h : ∀ a b : Bool, (!(op₁ (!a) (!b))) = op₂ a b) : binaryOpDual op₁ = op₂ := by
  ext a b; exact h a b

/-- Under Church / De Morgan operator duality, conjunction maps to disjunction. -/
theorem binaryOpDual_opAnd : binaryOpDual opAnd = opOr :=
  binaryOpDual_eq fun a b ↦ by cases a <;> cases b <;> rfl

/-- Under Church / De Morgan operator duality, disjunction maps to conjunction. -/
theorem binaryOpDual_opOr : binaryOpDual opOr = opAnd :=
  binaryOpDual_eq fun a b ↦ by cases a <;> cases b <;> rfl

/-- Under Church / De Morgan operator duality, implication $\Rightarrow$ maps to converse
non-implication $\not\Leftarrow$. -/
theorem binaryOpDual_opImp : binaryOpDual opImp = opNconv :=
  binaryOpDual_eq fun a b ↦ by cases a <;> cases b <;> rfl

/-- Under Church / De Morgan operator duality, converse non-implication $\not\Leftarrow$ maps to
implication $\Rightarrow$. -/
theorem binaryOpDual_opNconv : binaryOpDual opNconv = opImp :=
  binaryOpDual_eq fun a b ↦ by cases a <;> cases b <;> rfl

/-- Under Church / De Morgan operator duality, constant false maps to constant true. -/
theorem binaryOpDual_opZero : binaryOpDual opZero = opOne :=
  binaryOpDual_eq fun a b ↦ by cases a <;> cases b <;> rfl

/-- Under Church / De Morgan operator duality, constant true maps to constant false. -/
theorem binaryOpDual_opOne : binaryOpDual opOne = opZero :=
  binaryOpDual_eq fun a b ↦ by cases a <;> cases b <;> rfl

end ConcreteOperators

/-! ### Hamming-Weight Stratification `op_0 .. op_4` -/

section Stratification

/-- Hamming weight (number of `1` entries) of a 4-place vector `Fin 4 → ZMod 2`. -/
def vec4HammingWeight (x : Fin 4 → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = 1).card

lemma vec4HammingWeight_def (x : Fin 4 → ZMod 2) :
    vec4HammingWeight x = (Finset.univ.filter fun i ↦ x i = 1).card := rfl

/-- `vec4HammingWeight x` agrees with Mathlib's `hammingDist x 0`. -/
theorem vec4HammingWeight_eq_hammingDist_zero (x : Fin 4 → ZMod 2) :
    vec4HammingWeight x = hammingDist x 0 := by
  rw [vec4HammingWeight_def, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply]
  exact (show ∀ z : ZMod 2, z = 1 ↔ z ≠ 0 by decide) (x i)

/-- The Hamming weight of any `x : Fin 4 → ZMod 2` is at most `4`. -/
theorem vec4HammingWeight_le_four (x : Fin 4 → ZMod 2) : vec4HammingWeight x ≤ 4 := by
  calc vec4HammingWeight x ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
    _ = 4 := by simp

/-- Adding `1` (`1111`) reverses Hamming weight via `w ↦ 4 - w`. -/
theorem vec4HammingWeight_add_one (x : Fin 4 → ZMod 2) :
    vec4HammingWeight (x + 1) = 4 - vec4HammingWeight x := by
  have hcompl : (Finset.univ.filter fun i : Fin 4 ↦ (x + 1) i = 1) =
      (Finset.univ.filter fun i : Fin 4 ↦ x i = 1)ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Pi.add_apply,
      Pi.one_apply]
    exact (show ∀ z : ZMod 2, z + 1 = 1 ↔ z ≠ 1 by decide) (x i)
  rw [vec4HammingWeight_def, vec4HammingWeight_def, hcompl, Finset.card_compl, Fintype.card_fin]

/-- Adding two 4-place vectors of odd Hamming weight in `Fin 4 → ZMod 2` yields a vector of
even Hamming weight. -/
theorem vec4HammingWeight_add_even_of_odd {x y : Fin 4 → ZMod 2}
    (hx : Odd (vec4HammingWeight x)) (hy : Odd (vec4HammingWeight y)) :
    Even (vec4HammingWeight (x + y)) := by
  rw [Nat.odd_iff, vec4HammingWeight_def] at hx hy
  rw [Nat.even_iff, vec4HammingWeight_def]
  revert x y
  decide

/-- Stratum `op_w` of binary Boolean operators whose 4-place number string has Hamming
weight `w`. -/
def opStratum (w : ℕ) : Finset (Bool → Bool → Bool) :=
  Finset.univ.filter fun op ↦ vec4HammingWeight (binaryOpNumberString op) = w

lemma opStratum_def (w : ℕ) :
    opStratum w = Finset.univ.filter fun op ↦ vec4HammingWeight (binaryOpNumberString op) = w :=
  rfl

@[simp, grind =] lemma mem_opStratum_iff {w : ℕ} {op : Bool → Bool → Bool} :
    op ∈ opStratum w ↔ vec4HammingWeight (binaryOpNumberString op) = w := by
  simp [opStratum_def]

/-- Every binary operator in the weight-`1` or weight-`3` strata (`opStratum 1 ∪ opStratum 3`)
has odd Hamming weight ("unevenly heterogeneous"). -/
theorem opStratum_one_or_three_odd_weight :
    ∀ op ∈ opStratum 1 ∪ opStratum 3,
      Odd (vec4HammingWeight (binaryOpNumberString op)) := by
  intro op hop
  rcases Finset.mem_union.mp hop with h1 | h3
  · rw [mem_opStratum_iff.mp h1]; decide
  · rw [mem_opStratum_iff.mp h3]; decide

private lemma opStratum_eq_of_image {w : ℕ} {S : Finset (Bool → Bool → Bool)}
    (h : (Finset.univ.filter fun x : Fin 4 → ZMod 2 ↦ vec4HammingWeight x = w) =
      S.image binaryOpNumberString) :
    opStratum w = S := by
  ext op
  rw [mem_opStratum_iff]
  have hmem : vec4HammingWeight (binaryOpNumberString op) = w ↔
      binaryOpNumberString op ∈ S.image binaryOpNumberString := by
    simp [← h]
  rw [hmem, Finset.mem_image]
  exact ⟨fun ⟨op', hop', heq⟩ ↦ binaryOpNumberString.injective heq ▸ hop',
    fun hop ↦ ⟨op, hop, rfl⟩⟩

/-- Weight-`0` stratum: `opStratum 0 = {opZero}`. -/
theorem opStratum_zero : opStratum 0 = {opZero} := by
  refine opStratum_eq_of_image ?_
  simp only [Finset.image_singleton, binaryOpNumberString_opZero, vec4HammingWeight_def]
  decide

/-- Weight-`1` stratum: `opStratum 1 = {opAnd, opNimp, opNconv, opNor}`. -/
theorem opStratum_one : opStratum 1 = {opAnd, opNimp, opNconv, opNor} := by
  refine opStratum_eq_of_image ?_
  simp only [Finset.image_insert, Finset.image_singleton, binaryOpNumberString_opAnd,
    binaryOpNumberString_opNimp, binaryOpNumberString_opNconv, binaryOpNumberString_opNor,
    vec4HammingWeight_def]
  decide

/-- Weight-`2` stratum (the six selector operators):
`opStratum 2 = {opP, opQ, opNotP, opNotQ, opIff, opXor}`. -/
theorem opStratum_two : opStratum 2 = {opP, opQ, opNotP, opNotQ, opIff, opXor} := by
  refine opStratum_eq_of_image ?_
  simp only [Finset.image_insert, Finset.image_singleton, binaryOpNumberString_opP,
    binaryOpNumberString_opQ, binaryOpNumberString_opNotP, binaryOpNumberString_opNotQ,
    binaryOpNumberString_opIff, binaryOpNumberString_opXor, vec4HammingWeight_def]
  decide

/-- Weight-`3` stratum: `opStratum 3 = {opOr, opImp, opConv, opNand}`. -/
theorem opStratum_three : opStratum 3 = {opOr, opImp, opConv, opNand} := by
  refine opStratum_eq_of_image ?_
  simp only [Finset.image_insert, Finset.image_singleton, binaryOpNumberString_opOr,
    binaryOpNumberString_opImp, binaryOpNumberString_opConv, binaryOpNumberString_opNand,
    vec4HammingWeight_def]
  decide

/-- Weight-`4` stratum: `opStratum 4 = {opOne}`. -/
theorem opStratum_four : opStratum 4 = {opOne} := by
  refine opStratum_eq_of_image ?_
  simp only [Finset.image_singleton, binaryOpNumberString_opOne, vec4HammingWeight_def]
  decide

/-- `opStratum 0` has cardinality `1`. -/
theorem card_opStratum_zero : (opStratum 0).card = 1 := by
  rw [opStratum_zero, Finset.card_singleton]

/-- `opStratum 1` has cardinality `4`. -/
theorem card_opStratum_one : (opStratum 1).card = 4 := by
  rw [card_image_binaryOpNumberString, opStratum_one]; simp

/-- `opStratum 2` has cardinality `6`. -/
theorem card_opStratum_two : (opStratum 2).card = 6 := by
  rw [card_image_binaryOpNumberString, opStratum_two]; simp

/-- `opStratum 3` has cardinality `4`. -/
theorem card_opStratum_three : (opStratum 3).card = 4 := by
  rw [card_image_binaryOpNumberString, opStratum_three]; simp

/-- `opStratum 4` has cardinality `1`. -/
theorem card_opStratum_four : (opStratum 4).card = 1 := by
  rw [opStratum_four, Finset.card_singleton]

end Stratification

/-! ### The 6 Selectors `p_1..p_4, q_1..q_2`, Sharp Addition Laws, and Shifts -/

section Selectors

/-- The four `p`-selectors (`p_1, p_2, p_3, p_4` in 1-based paper indexing):
`0 ↦ ![1, 1, 0, 0]`, `1 ↦ ![0, 1, 1, 0]`, `2 ↦ ![0, 0, 1, 1]`, `3 ↦ ![1, 0, 0, 1]`. -/
def selectorP : Fin 4 → (Fin 4 → ZMod 2)
  | 0 => ![1, 1, 0, 0]
  | 1 => ![0, 1, 1, 0]
  | 2 => ![0, 0, 1, 1]
  | 3 => ![1, 0, 0, 1]

lemma selectorP_def (i : Fin 4) :
    selectorP i = match i with
      | 0 => ![1, 1, 0, 0]
      | 1 => ![0, 1, 1, 0]
      | 2 => ![0, 0, 1, 1]
      | 3 => ![1, 0, 0, 1] := rfl

@[simp, grind =] lemma selectorP_zero : selectorP 0 = ![1, 1, 0, 0] := rfl
@[simp, grind =] lemma selectorP_one : selectorP 1 = ![0, 1, 1, 0] := rfl
@[simp, grind =] lemma selectorP_two : selectorP 2 = ![0, 0, 1, 1] := rfl
@[simp, grind =] lemma selectorP_three : selectorP 3 = ![1, 0, 0, 1] := rfl

/-- The two `q`-selectors (`q_1, q_2` in 1-based paper indexing):
`0 ↦ ![1, 0, 1, 0]`, `1 ↦ ![0, 1, 0, 1]`. -/
def selectorQ : Fin 2 → (Fin 4 → ZMod 2)
  | 0 => ![1, 0, 1, 0]
  | 1 => ![0, 1, 0, 1]

lemma selectorQ_def (j : Fin 2) :
    selectorQ j = match j with
      | 0 => ![1, 0, 1, 0]
      | 1 => ![0, 1, 0, 1] := rfl

@[simp, grind =] lemma selectorQ_zero : selectorQ 0 = ![1, 0, 1, 0] := rfl
@[simp, grind =] lemma selectorQ_one : selectorQ 1 = ![0, 1, 0, 1] := rfl

/-- Evaluating the first coordinate `x ↦ x 0` along `binaryInputZMod2` yields `selectorP 0`. -/
theorem binaryZMod2RingEquivVec4_proj_zero :
    binaryZMod2RingEquivVec4 (fun x ↦ x 0) = selectorP 0 := by
  ext k; fin_cases k <;> simp

/-- Evaluating the second coordinate `x ↦ x 1` along `binaryInputZMod2` yields `selectorQ 0`. -/
theorem binaryZMod2RingEquivVec4_proj_one :
    binaryZMod2RingEquivVec4 (fun x ↦ x 1) = selectorQ 0 := by
  ext k; fin_cases k <;> simp

/-- A 4-place vector `s : Fin 4 → ZMod 2` is a selector vector if it is equally heterogeneous
(has exactly two `1` entries and two `0` entries). -/
def IsSelectorVec (s : Fin 4 → ZMod 2) : Prop := vec4HammingWeight s = 2

lemma isSelectorVec_def (s : Fin 4 → ZMod 2) :
    IsSelectorVec s = (vec4HammingWeight s = 2) := rfl

@[simp, grind =] lemma isSelectorVec_iff (s : Fin 4 → ZMod 2) :
    IsSelectorVec s ↔ vec4HammingWeight s = 2 := Iff.rfl

/-- The finset of all six selector vectors `{p_1, p_2, p_3, p_4, q_1, q_2}`. -/
def allSelectorVecs : Finset (Fin 4 → ZMod 2) :=
  {selectorP 0, selectorP 1, selectorP 2, selectorP 3, selectorQ 0, selectorQ 1}

lemma allSelectorVecs_def :
    allSelectorVecs =
      {selectorP 0, selectorP 1, selectorP 2, selectorP 3, selectorQ 0, selectorQ 1} := rfl

/-- The weight-`2` selector vectors are precisely `{selectorP 0, selectorP 1, selectorP 2,
selectorP 3, selectorQ 0, selectorQ 1}`. -/
theorem allSelectorVecs_eq_filter :
    (Finset.univ.filter fun s : Fin 4 → ZMod 2 ↦ vec4HammingWeight s = 2) =
      {selectorP 0, selectorP 1, selectorP 2, selectorP 3, selectorQ 0, selectorQ 1} := by
  ext s
  simp only [Finset.mem_insert, Finset.mem_singleton, vec4HammingWeight_def]
  revert s
  decide

/-- Membership characterization of `IsSelectorVec`. -/
theorem isSelectorVec_iff_mem (s : Fin 4 → ZMod 2) :
    IsSelectorVec s ↔
      s ∈ ({selectorP 0, selectorP 1, selectorP 2, selectorP 3, selectorQ 0, selectorQ 1} :
        Finset (Fin 4 → ZMod 2)) := by
  rw [isSelectorVec_iff, ← allSelectorVecs_eq_filter, Finset.mem_filter]
  simp

/-- There are exactly `6` selector vectors in `Fin 4 → ZMod 2`. -/
theorem card_allSelectorVecs :
    ({selectorP 0, selectorP 1, selectorP 2, selectorP 3, selectorQ 0, selectorQ 1} :
      Finset (Fin 4 → ZMod 2)).card = 6 := by
  decide

/-- Complement of `selectorP 0` (`p_1`): `selectorP 0 + 1 = selectorP 2` (`p_3`). -/
theorem selectorP_zero_add_one : selectorP 0 + 1 = selectorP 2 := by decide

/-- Complement of `selectorP 2` (`p_3`): `selectorP 2 + 1 = selectorP 0` (`p_1`). -/
theorem selectorP_two_add_one : selectorP 2 + 1 = selectorP 0 := by decide

/-- Complement of `selectorP 1` (`p_2`): `selectorP 1 + 1 = selectorP 3` (`p_4`). -/
theorem selectorP_one_add_one : selectorP 1 + 1 = selectorP 3 := by decide

/-- Complement of `selectorP 3` (`p_4`): `selectorP 3 + 1 = selectorP 1` (`p_2`). -/
theorem selectorP_three_add_one : selectorP 3 + 1 = selectorP 1 := by decide

/-- Complement of `selectorQ 0` (`q_1`): `selectorQ 0 + 1 = selectorQ 1` (`q_2`). -/
theorem selectorQ_zero_add_one : selectorQ 0 + 1 = selectorQ 1 := by decide

/-- Complement of `selectorQ 1` (`q_2`): `selectorQ 1 + 1 = selectorQ 0` (`q_1`). -/
theorem selectorQ_one_add_one : selectorQ 1 + 1 = selectorQ 0 := by decide

/-- Sum of `p_1` and `p_2`: `selectorP 0 + selectorP 1 = selectorQ 0`. -/
theorem selectorP_zero_add_selectorP_one : selectorP 0 + selectorP 1 = selectorQ 0 := by decide

/-- Sum of `p_1` and `p_4`: `selectorP 0 + selectorP 3 = selectorQ 1`. -/
theorem selectorP_zero_add_selectorP_three : selectorP 0 + selectorP 3 = selectorQ 1 := by decide

/-- Sum of `p_2` and `p_3`: `selectorP 1 + selectorP 2 = selectorQ 1`. -/
theorem selectorP_one_add_selectorP_two : selectorP 1 + selectorP 2 = selectorQ 1 := by decide

/-- Sum of `p_3` and `p_4`: `selectorP 2 + selectorP 3 = selectorQ 0`. -/
theorem selectorP_two_add_selectorP_three : selectorP 2 + selectorP 3 = selectorQ 0 := by decide

/-- Witness for the subscript discrepancy in $p_i + q_j = p_{i+j}$: in 1-based indexing,
$p_2 + q_1 = 0110 + 1010 = 1100 = p_1 \neq p_3 = 0011$. -/
theorem selectorP_one_add_selectorQ_zero_ne_selectorP_two :
    selectorP 1 + selectorQ 0 ≠ selectorP 2 := by decide

/-- Witness for the subscript discrepancy in $p_i + p_j = q_{i+j}$: in 1-based indexing,
$1 + 2 \equiv 1 + 4 \pmod 2$, yet $p_1 + p_2 = q_1$ whereas $p_1 + p_4 = q_2 \neq q_1$. -/
theorem not_exists_mod2_index_selectorP_add_selectorP :
    ¬ ∃ idx : ZMod 2 → Fin 2,
      selectorP 0 + selectorP 1 = selectorQ (idx (1 + 2)) ∧
        selectorP 0 + selectorP 3 = selectorQ (idx (1 + 4)) := by
  rintro ⟨idx, h12, h14⟩
  have heq : (1 + 2 : ZMod 2) = 1 + 4 := by decide
  rw [heq, ← h14] at h12
  exact absurd h12 (by decide)

/-- Sharp `p + p` selector addition law: for distinct `p`-selectors that are not complements,
`selectorP i + selectorP j` belongs to `{selectorQ 0, selectorQ 1}`. -/
theorem selectorP_add_selectorP_mem {i j : Fin 4} (hne : i ≠ j)
    (hcompl : selectorP i + selectorP j ≠ 1) :
    selectorP i + selectorP j ∈ ({selectorQ 0, selectorQ 1} : Set (Fin 4 → ZMod 2)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert i j hne hcompl
  decide

/-- Sharp `p + q` selector addition law: adding `selectorQ j` permutes `selectorP` via the Klein
four-group action `(0 1)(2 3)` (for `j = 0`) and `(0 3)(1 2)` (for `j = 1`). -/
theorem selectorP_add_selectorQ (i : Fin 4) (j : Fin 2) :
    selectorP i + selectorQ j =
      selectorP (if j = 0 then Equiv.swap 0 1 (Equiv.swap 2 3 i)
        else Equiv.swap 0 3 (Equiv.swap 1 2 i)) := by
  revert i j
  decide

/-- Every sum `selectorP i + selectorQ j` lies in `Set.range selectorP`. -/
theorem selectorP_add_selectorQ_mem_range (i : Fin 4) (j : Fin 2) :
    selectorP i + selectorQ j ∈ Set.range selectorP :=
  ⟨_, (selectorP_add_selectorQ i j).symm⟩

/-- Coordinatewise evaluation of a binary Boolean operator `op` on two 4-place `ZMod 2` selector
vectors `u, v : Fin 4 → ZMod 2`. -/
def evalOnVec4 (op : Bool → Bool → Bool) (u v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  fun k ↦ BooleanFunction.boolEquivZMod2
    (op (BooleanFunction.boolEquivZMod2.symm (u k))
      (BooleanFunction.boolEquivZMod2.symm (v k)))

lemma evalOnVec4_def (op : Bool → Bool → Bool) (u v : Fin 4 → ZMod 2) :
    evalOnVec4 op u v = fun k ↦ BooleanFunction.boolEquivZMod2
      (op (BooleanFunction.boolEquivZMod2.symm (u k))
        (BooleanFunction.boolEquivZMod2.symm (v k))) := rfl

@[simp, grind =] lemma evalOnVec4_apply (op : Bool → Bool → Bool) (u v : Fin 4 → ZMod 2)
    (k : Fin 4) :
    evalOnVec4 op u v k = BooleanFunction.boolEquivZMod2
      (op (BooleanFunction.boolEquivZMod2.symm (u k))
        (BooleanFunction.boolEquivZMod2.symm (v k))) := rfl

/-- Evaluating any binary operator `op` on the standard selectors `(selectorP 0, selectorQ 0)`
recovers `binaryOpNumberString op`. -/
theorem evalOnVec4_selectorP_zero_selectorQ_zero (op : Bool → Bool → Bool) :
    evalOnVec4 op (selectorP 0) (selectorQ 0) = binaryOpNumberString op := by
  ext k
  fin_cases k <;> simp [zmod2_beq_one_zero]

/-- Shift `(p_1, q_1)` on `opImp`: produces `binaryOpNumberString opImp = ![1, 0, 1, 1]`. -/
theorem evalOnVec4_opImp_selectorP_zero_selectorQ_zero :
    evalOnVec4 opImp (selectorP 0) (selectorQ 0) = binaryOpNumberString opImp :=
  evalOnVec4_selectorP_zero_selectorQ_zero opImp

/-- Shift `(p_1, q_1)` on `opIff`: produces `binaryOpNumberString opIff = ![1, 0, 0, 1]`. -/
theorem evalOnVec4_opIff_selectorP_zero_selectorQ_zero :
    evalOnVec4 opIff (selectorP 0) (selectorQ 0) = binaryOpNumberString opIff :=
  evalOnVec4_selectorP_zero_selectorQ_zero opIff

/-- Shift `(p_3, q_2)` on `opImp`: produces converse implication `binaryOpNumberString opConv =
![1, 1, 0, 1]`. -/
theorem evalOnVec4_opImp_selectorP_two_selectorQ_one :
    evalOnVec4 opImp (selectorP 2) (selectorQ 1) = binaryOpNumberString opConv := by
  rw [binaryOpNumberString_opConv]
  ext k; fin_cases k <;> simp [zmod2_beq_one_zero]

/-- Shift `(p_3, q_2)` on `opIff`: preserves `binaryOpNumberString opIff = ![1, 0, 0, 1]`. -/
theorem evalOnVec4_opIff_selectorP_two_selectorQ_one :
    evalOnVec4 opIff (selectorP 2) (selectorQ 1) = binaryOpNumberString opIff := by
  rw [binaryOpNumberString_opIff]
  ext k; fin_cases k <;> simp [zmod2_beq_one_zero]

/-- Shift `(p_4, q_1)` on `opImp`: produces disjunction `binaryOpNumberString opOr =
![1, 1, 1, 0]`. -/
theorem evalOnVec4_opImp_selectorP_three_selectorQ_zero :
    evalOnVec4 opImp (selectorP 3) (selectorQ 0) = binaryOpNumberString opOr := by
  rw [binaryOpNumberString_opOr]
  ext k; fin_cases k <;> simp [zmod2_beq_one_zero]

/-- Shift `(p_4, q_1)` on `opIff`: produces the first selector `selectorP 0 = ![1, 1, 0, 0]`. -/
theorem evalOnVec4_opIff_selectorP_three_selectorQ_zero :
    evalOnVec4 opIff (selectorP 3) (selectorQ 0) = selectorP 0 := by
  ext k; fin_cases k <;> simp [zmod2_beq_one_zero]

/-- Shift `(p_4, q_2)` on `opImp`: produces Sheffer stroke `binaryOpNumberString opNand =
![0, 1, 1, 1]`. -/
theorem evalOnVec4_opImp_selectorP_three_selectorQ_one :
    evalOnVec4 opImp (selectorP 3) (selectorQ 1) = binaryOpNumberString opNand := by
  rw [binaryOpNumberString_opNand]
  ext k; fin_cases k <;> simp [zmod2_beq_one_zero]

/-- Shift `(p_4, q_2)` on `opIff`: produces the third selector `selectorP 2 = ![0, 0, 1, 1]`. -/
theorem evalOnVec4_opIff_selectorP_three_selectorQ_one :
    evalOnVec4 opIff (selectorP 3) (selectorQ 1) = selectorP 2 := by
  ext k; fin_cases k <;> simp [zmod2_beq_one_zero]

/-- Section 4 Example 4.2 vector calculation: coordinatewise product of `p_1` (`1100`) and
`N(⇒)` (`1011`) equals `N(∧)` (`1000`). -/
theorem selectorP_zero_mul_binaryOpNumberString_opImp :
    selectorP 0 * binaryOpNumberString opImp = binaryOpNumberString opAnd := by
  rw [binaryOpNumberString_opImp, binaryOpNumberString_opAnd]
  decide

end Selectors

/-! ### Tarski's 4 Conjugate Sentences -/

section ConjugateSentences

/-- Tarski's inverse implication $\lnot p \Rightarrow \lnot q$: `opImp (!a) (!b)`. -/
def opInverse (a b : Bool) : Bool := opImp (!a) (!b)

lemma opInverse_def (a b : Bool) : opInverse a b = opImp (!a) (!b) := rfl

@[simp, grind =] lemma opInverse_apply (a b : Bool) : opInverse a b = (a || !b) := by
  cases a <;> cases b <;> rfl

/-- Tarski's contrapositive implication $\lnot p \Leftarrow \lnot q$: `opConv (!a) (!b)`. -/
def opContrapositive (a b : Bool) : Bool := opConv (!a) (!b)

lemma opContrapositive_def (a b : Bool) : opContrapositive a b = opConv (!a) (!b) := rfl

@[simp, grind =] lemma opContrapositive_apply (a b : Bool) :
    opContrapositive a b = (!a || b) := by
  cases a <;> cases b <;> rfl

/-- Conditional equals contrapositive: `opImp = opContrapositive`. -/
theorem opImp_eq_opContrapositive : opImp = opContrapositive := by
  ext a b; simp

/-- Inverse equals converse: `opInverse = opConv`. -/
theorem opInverse_eq_opConv : opInverse = opConv := by
  ext a b; simp

/-- Conditional--converse biconditional factorization:
`opIff a b = (opImp a b && opConv a b)`. -/
theorem opIff_eq_opImp_and_opConv (a b : Bool) :
    opIff a b = (opImp a b && opConv a b) := by
  cases a <;> cases b <;> rfl

/-- Conditional--inverse biconditional factorization:
`opIff a b = (opImp a b && opInverse a b)`. -/
theorem opIff_eq_opImp_and_opInverse (a b : Bool) :
    opIff a b = (opImp a b && opInverse a b) := by
  cases a <;> cases b <;> rfl

/-- Contrapositive--converse biconditional factorization:
`opIff a b = (opContrapositive a b && opConv a b)`. -/
theorem opIff_eq_opContrapositive_and_opConv (a b : Bool) :
    opIff a b = (opContrapositive a b && opConv a b) := by
  cases a <;> cases b <;> rfl

/-- Contrapositive--inverse biconditional factorization:
`opIff a b = (opContrapositive a b && opInverse a b)`. -/
theorem opIff_eq_opContrapositive_and_opInverse (a b : Bool) :
    opIff a b = (opContrapositive a b && opInverse a b) := by
  cases a <;> cases b <;> rfl

end ConjugateSentences

/-! ### Set-Theoretic and Unit-Square `[0, 1]^2` Venn Partition Geometrization -/

section VennPartition

variable {α : Type*} {j : ℕ}

/-- Elementary Venn region associated with a $j$-tuple of sets `A : Fin j → Set α` and polarity
assignment `b : Fin j → Bool`, given by $\bigcap_{i < j} A_i^{b_i}$. -/
def vennRegion (A : Fin j → Set α) (b : Fin j → Bool) : Set α :=
  ⋂ i : Fin j, if b i then A i else (A i)ᶜ

lemma vennRegion_def (A : Fin j → Set α) (b : Fin j → Bool) :
    vennRegion A b = ⋂ i : Fin j, if b i then A i else (A i)ᶜ := rfl

@[simp, grind =] lemma mem_vennRegion_iff {A : Fin j → Set α} {b : Fin j → Bool} {x : α} :
    x ∈ vennRegion A b ↔ ∀ i : Fin j, if b i then x ∈ A i else x ∉ A i := by
  rw [vennRegion_def, Set.mem_iInter]
  exact forall_congr' fun i ↦ by cases b i <;> simp

/-- Distinct truth assignments `b₁ ≠ b₂` yield disjoint Venn regions. -/
theorem pairwise_disjoint_vennRegion (A : Fin j → Set α) :
    Pairwise fun b₁ b₂ : Fin j → Bool ↦ Disjoint (vennRegion A b₁) (vennRegion A b₂) := by
  intro b₁ b₂ hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have h₁ := mem_vennRegion_iff.mp hx₁ i
  have h₂ := mem_vennRegion_iff.mp hx₂ i
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i
  · exact hi (hb₁.trans hb₂.symm)
  · rw [hb₁] at h₁; rw [hb₂] at h₂; exact h₁ h₂
  · rw [hb₁] at h₁; rw [hb₂] at h₂; exact h₂ h₁
  · exact hi (hb₁.trans hb₂.symm)

/-- The $2^j$ elementary Venn regions partition `Set.univ`. -/
theorem iUnion_vennRegion_eq_univ (A : Fin j → Set α) :
    (⋃ b : Fin j → Bool, vennRegion A b) = Set.univ := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨fun i ↦ decide (x ∈ A i), mem_vennRegion_iff.mpr fun i ↦ ?_⟩
  by_cases hx : x ∈ A i <;> simp [hx]

/-- Union of elementary Venn regions indexed by `S : Finset (Fin j → Bool)`. -/
def vennUnion (A : Fin j → Set α) (S : Finset (Fin j → Bool)) : Set α :=
  ⋃ b ∈ S, vennRegion A b

lemma vennUnion_def (A : Fin j → Set α) (S : Finset (Fin j → Bool)) :
    vennUnion A S = ⋃ b ∈ S, vennRegion A b := rfl

@[simp, grind =] lemma mem_vennUnion_iff {A : Fin j → Set α} {S : Finset (Fin j → Bool)} {x : α} :
    x ∈ vennUnion A S ↔ ∃ b ∈ S, x ∈ vennRegion A b := by
  simp [vennUnion_def]

/-- `vennUnion` sends `∅` to `∅`. -/
@[simp, grind =] theorem vennUnion_empty (A : Fin j → Set α) : vennUnion A ∅ = ∅ := by
  simp [vennUnion_def]

/-- `vennUnion` sends `Finset.univ` to `Set.univ`. -/
@[simp, grind =] theorem vennUnion_univ (A : Fin j → Set α) :
    vennUnion A Finset.univ = Set.univ := by
  simpa [vennUnion_def] using iUnion_vennRegion_eq_univ A

/-- `vennUnion` on a singleton `{b}` equals `vennRegion A b`. -/
@[simp, grind =] theorem vennUnion_singleton (A : Fin j → Set α) (b : Fin j → Bool) :
    vennUnion A {b} = vennRegion A b := by
  simp [vennUnion_def]

/-- `vennUnion` preserves binary unions. -/
@[simp, grind =] theorem vennUnion_union (A : Fin j → Set α) (S T : Finset (Fin j → Bool)) :
    vennUnion A (S ∪ T) = vennUnion A S ∪ vennUnion A T := by
  ext x
  simp only [mem_vennUnion_iff, Finset.mem_union, Set.mem_union]
  aesop

/-- `vennUnion` preserves binary intersections. -/
@[simp, grind =] theorem vennUnion_inter (A : Fin j → Set α) (S T : Finset (Fin j → Bool)) :
    vennUnion A (S ∩ T) = vennUnion A S ∩ vennUnion A T := by
  ext x
  simp only [mem_vennUnion_iff, Finset.mem_inter, Set.mem_inter_iff]
  refine ⟨fun ⟨b, ⟨hbS, hbT⟩, hx⟩ ↦ ⟨⟨b, hbS, hx⟩, ⟨b, hbT, hx⟩⟩, ?_⟩
  rintro ⟨⟨b₁, hb₁, hx₁⟩, ⟨b₂, hb₂, hx₂⟩⟩
  have heq : b₁ = b₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_vennRegion A hne) hx₁ hx₂
  subst heq
  exact ⟨b₁, ⟨hb₁, hb₂⟩, hx₁⟩

/-- `vennUnion` preserves complements. -/
@[simp, grind =] theorem vennUnion_compl (A : Fin j → Set α) (S : Finset (Fin j → Bool)) :
    vennUnion A Sᶜ = (vennUnion A S)ᶜ := by
  ext x
  obtain ⟨b₀, hb₀⟩ := Set.mem_iUnion.mp ((iUnion_vennRegion_eq_univ A).symm ▸ Set.mem_univ x)
  have huniq : ∀ b, x ∈ vennRegion A b ↔ b = b₀ := fun b ↦
    ⟨fun hxb ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_vennRegion A hne) hxb hb₀,
      fun heq ↦ heq ▸ hb₀⟩
  simp [mem_vennUnion_iff, huniq]

/-- When all $2^j$ elementary Venn regions are nonempty, `vennUnion A` is injective on
`Finset (Fin j → Bool)`. -/
theorem vennUnion_injective {A : Fin j → Set α}
    (hne : ∀ b : Fin j → Bool, (vennRegion A b).Nonempty) :
    Function.Injective (vennUnion A) := by
  intro S T hST
  ext b
  obtain ⟨x, hx⟩ := hne b
  have hmem : ∀ U : Finset (Fin j → Bool), x ∈ vennUnion A U ↔ b ∈ U := fun U ↦ by
    rw [mem_vennUnion_iff]
    refine ⟨fun ⟨b', hb'U, hx'⟩ ↦ ?_, fun hbU ↦ ⟨b, hbU, hx⟩⟩
    have heq : b' = b := by
      by_contra hne'
      exact Set.disjoint_left.mp (pairwise_disjoint_vennRegion A hne') hx' hx
    exact heq ▸ hb'U
  rw [← hmem S, ← hmem T, hST]

/-- When all $2^j$ elementary Venn regions are nonempty, the Venn-generated subset family has
exact cardinality $2^{2^j}$. -/
theorem card_map_vennUnion {A : Fin j → Set α}
    (hne : ∀ b : Fin j → Bool, (vennRegion A b).Nonempty) :
    (Finset.univ.map ⟨vennUnion A, vennUnion_injective hne⟩).card = 2 ^ (2 ^ j) := by
  simp [Finset.card_univ, Fintype.card_finset]

/-- First two-set Venn area (`![true, true]`): intersection $P \cap Q$. -/
theorem vennRegion_two_true_true (P Q : Set α) :
    vennRegion ![P, Q] ![true, true] = P ∩ Q := by
  ext x; simp [Fin.forall_fin_two]

/-- Second two-set Venn area (`![true, false]`): difference $P \setminus Q$. -/
theorem vennRegion_two_true_false (P Q : Set α) :
    vennRegion ![P, Q] ![true, false] = P \ Q := by
  ext x; simp [Fin.forall_fin_two]

/-- Third two-set Venn area (`![false, true]`): difference $Q \setminus P$. -/
theorem vennRegion_two_false_true (P Q : Set α) :
    vennRegion ![P, Q] ![false, true] = Q \ P := by
  ext x; simp [Fin.forall_fin_two, and_comm]

/-- Fourth two-set Venn area (`![false, false]`): exterior $P^c \cap Q^c$. -/
theorem vennRegion_two_false_false (P Q : Set α) :
    vennRegion ![P, Q] ![false, false] = Pᶜ ∩ Qᶜ := by
  ext x; simp [Fin.forall_fin_two]

end VennPartition

section UnitSquareModel

/-- The Euclidean unit square $[0, 1] \times [0, 1] \subseteq \mathbb{R}^2$. -/
abbrev UnitSquare : Type :=
  { x : ℝ × ℝ // x.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.2 ∈ Set.Icc (0 : ℝ) 1 }

/-- Canonical equivalence `UnitSquare ≃ unitInterval × unitInterval` identifying `[0, 1]^2` with
the product of two copies of Mathlib's `unitInterval`. -/
def unitSquareEquivUnitIntervalProd : UnitSquare ≃ unitInterval × unitInterval where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun p := ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma unitSquareEquivUnitIntervalProd_def :
    unitSquareEquivUnitIntervalProd.toFun =
        (fun x : UnitSquare ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)) ∧
      unitSquareEquivUnitIntervalProd.invFun =
        fun p : unitInterval × unitInterval ↦ ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩ :=
  ⟨rfl, rfl⟩

@[simp, grind =] lemma unitSquareEquivUnitIntervalProd_apply (x : UnitSquare) :
    unitSquareEquivUnitIntervalProd x = (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩) := rfl

@[simp, grind =] lemma unitSquareEquivUnitIntervalProd_symm_apply (p : unitInterval × unitInterval)
  :
    unitSquareEquivUnitIntervalProd.symm p = ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩ := rfl

/-- Left half $\{ (x, y) \in [0, 1]^2 \mid x \le 1/2 \}$ representing selector $p$ in $[0, 1]^2$. -/
def unitSquareHalfP : Set UnitSquare := { x | x.val.1 ≤ 1 / 2 }

lemma unitSquareHalfP_def : unitSquareHalfP = { x : UnitSquare | x.val.1 ≤ 1 / 2 } := rfl

@[simp, grind =] lemma mem_unitSquareHalfP_iff (x : UnitSquare) :
    x ∈ unitSquareHalfP ↔ x.val.1 ≤ 1 / 2 := Iff.rfl

/-- Bottom half $\{ (x, y) \in [0, 1]^2 \mid y \le 1/2 \}$ representing selector $q$ in
$[0, 1]^2$. -/
def unitSquareHalfQ : Set UnitSquare := { x | x.val.2 ≤ 1 / 2 }

lemma unitSquareHalfQ_def : unitSquareHalfQ = { x : UnitSquare | x.val.2 ≤ 1 / 2 } := rfl

@[simp, grind =] lemma mem_unitSquareHalfQ_iff (x : UnitSquare) :
    x ∈ unitSquareHalfQ ↔ x.val.2 ≤ 1 / 2 := Iff.rfl

/-- All four elementary Venn regions of `(unitSquareHalfP, unitSquareHalfQ)` in `[0, 1]^2` are
nonempty, witnessed by $(1/4, 1/4)$, $(1/4, 3/4)$, $(3/4, 1/4)$, and $(3/4, 3/4)$. -/
theorem vennRegion_unitSquare_nonempty :
    ∀ b : Fin 2 → Bool, (vennRegion ![unitSquareHalfP, unitSquareHalfQ] b).Nonempty := by
  intro b
  let c : Bool → ℝ := fun flag ↦ if flag then 1 / 4 else 3 / 4
  have hc_mem : ∀ flag : Bool, c flag ∈ Set.Icc (0 : ℝ) 1 := fun flag ↦ by
    cases flag <;> constructor <;> norm_num [c]
  refine ⟨⟨(c (b 0), c (b 1)), hc_mem (b 0), hc_mem (b 1)⟩, mem_vennRegion_iff.mpr fun i ↦ ?_⟩
  fin_cases i
  · by_cases hb : b 0 = true <;> simp [c, hb] <;> norm_num
  · by_cases hb : b 1 = true <;> simp [c, hb] <;> norm_num

/-- `vennUnion` for `(unitSquareHalfP, unitSquareHalfQ)` in `[0, 1]^2` is injective, embedding all
16 subsets of the four Venn areas faithfully into `Set UnitSquare`. -/
theorem vennUnion_unitSquare_injective :
    Function.Injective (vennUnion ![unitSquareHalfP, unitSquareHalfQ]) :=
  vennUnion_injective vennRegion_unitSquare_nonempty

/-- The Venn-generated Boolean algebra of subsets of `[0, 1]^2` from `unitSquareHalfP` and
`unitSquareHalfQ` has exact cardinality `16`. -/
theorem card_map_vennUnion_unitSquare :
    (Finset.univ.map
      ⟨vennUnion ![unitSquareHalfP, unitSquareHalfQ], vennUnion_unitSquare_injective⟩).card =
        16 :=
  card_map_vennUnion vennRegion_unitSquare_nonempty

end UnitSquareModel

end Papers.arxiv_2602_06272
