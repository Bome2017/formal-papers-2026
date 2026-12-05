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

public import Papers.arxiv_2602_06272.PolynomialFamilies

/-!
# PBNF Family Tables, Conjugate Sentences, and the First PBNF Theorem

Computes the complete canonical and factored polynomial evaluations across all propositional
connectives in the four principal PBNF families (`pbnfNormal`, `pbnfComplement`, `pbnfPullback`,
`pbnfPullbackCompl`) and the two hybrid families (`pbnfHybridPQCompl1`, `pbnfHybridPQCompl0`),
formalizes Tarski's conjugate-sentence equivalences and biconditional factorizations, witnesses the
$\iota_1/\iota_0$ pullback column-swap discrepancy in Section 3, and proves the nine string and
symbol equations of the First Polynomial Boolean Normal Form Theorem (Theorem 5.5) from Pelle
Brooke Borgeke, *"PBNF-transform as a formulation of Propositional Calculus, I"*
(`arXiv:2602.06272v1`).

## Main declarations

- **Complete 19 × 4 Section 3 family table**: canonical `@[simp, grind =]` evaluations and
  factored forms for `opP`, `opNotP`, `opQ`, `opNotQ`, `uNot`, `opOr`, `opAnd`, `opImp`, `opNimp`,
  `opInverse`, `opConv`, `opNconv`, `opContrapositive`, `opNor`, `opNand`, `opIff`, `opXor`,
  `opOne`, `opZero`.
- **Hybrid families $g(p, q', 1)$ and $g(p, q', 0)$**: `pbnfHybridPQCompl1_opAnd`,
  `pbnfHybridPQCompl1_opOr`, `pbnfHybridPQCompl1_opImp`, `pbnfHybridPQCompl1_opIff`,
  `pbnfHybridPQCompl0_opAnd`, `pbnfHybridPQCompl0_opOr`, `pbnfHybridPQCompl0_opImp`,
  `pbnfHybridPQCompl0_opIff`.
- **Section 2 conjugate sentences & biconditional factorizations**:
  `pbnfNormal_opImp_eq_opContrapositive`, `pbnfNormal_opInverse_eq_opConv`,
  `pbnfPullbackCompl_opImp_eq_opContrapositive`, `pbnfPullbackCompl_opInverse_eq_opConv`,
  `booleanization_pbnfNormal_opImp_mul_opConv`, `booleanization_pbnfNormal_opImp_mul_opInverse`,
  `booleanization_pbnfNormal_opContrapositive_mul_opConv`,
  `booleanization_pbnfNormal_opContrapositive_mul_opInverse`.
- **Section 3 $\iota_1/\iota_0$ constant-row discrepancy witnesses**:
  `booleanization_mk_compl_mul_X0_mul_X1`, `booleanization_mk_X0_mul_compl_mul_compl`,
  `pbnfPullback_opOne_ne_zero`, `pbnfPullbackCompl_opOne_ne_one`.
- **Section 5 First PBNF Theorem (Theorem 5.5)**: `firstPBNF_row1_string`..`firstPBNF_row9_poly`,
  `pbnfNormal_opOr_add_opNor`.

## Source correspondence

`arXiv:2602.06272v1`:
- **Section 1 (Equations (1.1)--(1.2))**: `pbnfPullbackCompl_opAnd_factored`, `pbnfNormal_opOr`,
  `pbnfNormal_opAnd`.
- **Section 2 (Equations (2.8)--(2.10) and Remark 2.2 Conjugate Sentences table)**:
  `pbnfNormal_opIff`, `pbnfPullbackCompl_opIff`, `pbnfNormal_opImp_factored`..
  `booleanization_pbnfNormal_opContrapositive_mul_opInverse`.
- **Section 3 (Principal Family Table)**: all 19 rows × 4 principal families plus the two hybrid
  families `g(p, q', 1)` and `g(p, q', 0)`.
- **Section 5 (Theorem 5.5 and Example 5.6)**: `firstPBNF_row1_string`..`firstPBNF_row9_poly`,
  `pbnfNormal_opOr_add_opNor`.

## Formalization notes

- **Section 3, Principal Family Table rows $\iota_1$ and $\iota_0$ in columns $\mathcal{H}''$ and
  $\mathcal{H}^{**}$ (`arXiv:2602.06272v1`)**: In columns $\mathcal{H}^*$ ($a_0 = 1$, where $1$
  denotes True) and $\mathcal{H}'$ ($a_0 = 0$, where $0$ denotes True), the table writes
  $(p + 1)pq + 1 \equiv 1$ and $(p + 1)pq \equiv 0$ for $\iota_1$, and $(p + 1)pq \equiv 0$ and
  $(p + 1)pq + 1 \equiv 1$ for $\iota_0$ (`booleanization_mk_compl_mul_X0_mul_X1`). Negating both
  inputs $(p, q) \mapsto (p', q')$ leaves constant operators $\iota_1, \iota_0$ invariant, so
  $\mathcal{H}'' = g(p', q', 1)$ assigns $1$ to $\iota_1$ and $0$ to $\iota_0$
  (`pbnfPullback_opOne`, `pbnfPullback_opZero`), while $\mathcal{H}^{**} = g(p', q', 0)$ assigns
  $0$ to $\iota_1$ and $1$ to $\iota_0$ (`pbnfPullbackCompl_opOne`, `pbnfPullbackCompl_opZero`).
  The table swaps $+ 1$ between $\mathcal{H}''$ and $\mathcal{H}^{**}$ (see
  `booleanization_mk_X0_mul_compl_mul_compl`, `pbnfPullback_opOne_ne_zero`,
  `pbnfPullbackCompl_opOne_ne_one`). -/

@[expose] public section

namespace Papers.arxiv_2602_06272

section FamilyTables

private lemma mvPoly_two_eq_zero {σ : Type*} : (2 : MvPolynomial σ (ZMod 2)) = 0 := by
  rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma mvPoly_add_self {σ : Type*} (P : MvPolynomial σ (ZMod 2)) : P + P = 0 := by
  rw [← two_mul, mvPoly_two_eq_zero, zero_mul]

private noncomputable def quadPolyLocal (a₁ a₂ a₃ a₄ : ZMod 2) :
    MvPolynomial (Fin 2) (ZMod 2) :=
  MvPolynomial.C a₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C a₂ * MvPolynomial.X 0 +
    MvPolynomial.C a₃ * MvPolynomial.X 1 +
    MvPolynomial.C a₄

private lemma isMultilinearPoly_quadPolyLocal (a₁ a₂ a₃ a₄ : ZMod 2) :
    BooleanFunction.IsMultilinearPoly (quadPolyLocal a₁ a₂ a₃ a₄) :=
  (isMultilinearPoly_fin2_iff (quadPolyLocal a₁ a₂ a₃ a₄)).mpr ⟨a₁, a₂, a₃, a₄, rfl⟩

private lemma eval_quadPolyLocal (a₁ a₂ a₃ a₄ : ZMod 2) (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x (quadPolyLocal a₁ a₂ a₃ a₄) =
      a₁ * x 0 * x 1 + a₂ * x 0 + a₃ * x 1 + a₄ := by
  simp [quadPolyLocal]

private lemma pbnfFamily_eq_of_quadPoly {s₁ s₂ : Fin 4 → ZMod 2}
    (hs : IsCompatibleSelectorPair s₁ s₂) (a₀ a₁ a₂ a₃ a₄ : ZMod 2)
    (op : Bool → Bool → Bool) {Q : MvPolynomial (Fin 2) (ZMod 2)}
    (hQ : Q = quadPolyLocal a₁ a₂ a₃ a₄)
    (hval : ∀ k : Fin 4,
      a₁ * s₁ k * s₂ k + a₂ * s₁ k + a₃ * s₂ k + a₄ =
        BooleanFunction.boolEquivZMod2 (op (binaryInput k).1 (binaryInput k).2) + (1 + a₀)) :
    (pbnfFamilyEquiv hs a₀ op).1 = Q := by
  subst hQ
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (pbnfFamilyEquiv hs a₀ op).2 (isMultilinearPoly_quadPolyLocal a₁ a₂ a₃ a₄) fun x ↦ ?_
  obtain ⟨k, rfl⟩ := (selectorPairEquiv hs).surjective x
  rw [selectorPairEquiv_apply, eval_pbnfFamilyEquiv, eval_quadPolyLocal, binaryOpNumberString_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact (hval k).symm

private lemma pbnfNormal_eq {a₁ a₂ a₃ a₄ : ZMod 2} {op : Bool → Bool → Bool}
    {Q : MvPolynomial (Fin 2) (ZMod 2)} (hQ : Q = quadPolyLocal a₁ a₂ a₃ a₄)
    (hval : ∀ k : Fin 4,
      a₁ * selectorP 0 k * selectorQ 0 k + a₂ * selectorP 0 k + a₃ * selectorQ 0 k + a₄ =
        BooleanFunction.boolEquivZMod2 (op (binaryInput k).1 (binaryInput k).2) + (1 + 1)) :
    pbnfNormal op = Q := pbnfFamily_eq_of_quadPoly isCompatible_p_q 1 a₁ a₂ a₃ a₄ op hQ hval

private lemma pbnfComplement_eq {a₁ a₂ a₃ a₄ : ZMod 2} {op : Bool → Bool → Bool}
    {Q : MvPolynomial (Fin 2) (ZMod 2)} (hQ : Q = quadPolyLocal a₁ a₂ a₃ a₄)
    (hval : ∀ k : Fin 4,
      a₁ * selectorP 0 k * selectorQ 0 k + a₂ * selectorP 0 k + a₃ * selectorQ 0 k + a₄ =
        BooleanFunction.boolEquivZMod2 (op (binaryInput k).1 (binaryInput k).2) + (1 + 0)) :
    pbnfComplement op = Q := pbnfFamily_eq_of_quadPoly isCompatible_p_q 0 a₁ a₂ a₃ a₄ op hQ hval

private lemma pbnfPullback_eq {a₁ a₂ a₃ a₄ : ZMod 2} {op : Bool → Bool → Bool}
    {Q : MvPolynomial (Fin 2) (ZMod 2)} (hQ : Q = quadPolyLocal a₁ a₂ a₃ a₄)
    (hval : ∀ k : Fin 4,
      a₁ * selectorP 2 k * selectorQ 1 k + a₂ * selectorP 2 k + a₃ * selectorQ 1 k + a₄ =
        BooleanFunction.boolEquivZMod2 (op (binaryInput k).1 (binaryInput k).2) + (1 + 1)) :
    pbnfPullback op = Q :=
  pbnfFamily_eq_of_quadPoly isCompatible_notP_notQ 1 a₁ a₂ a₃ a₄ op hQ hval

private lemma pbnfPullbackCompl_eq {a₁ a₂ a₃ a₄ : ZMod 2} {op : Bool → Bool → Bool}
    {Q : MvPolynomial (Fin 2) (ZMod 2)} (hQ : Q = quadPolyLocal a₁ a₂ a₃ a₄)
    (hval : ∀ k : Fin 4,
      a₁ * selectorP 2 k * selectorQ 1 k + a₂ * selectorP 2 k + a₃ * selectorQ 1 k + a₄ =
        BooleanFunction.boolEquivZMod2 (op (binaryInput k).1 (binaryInput k).2) + (1 + 0)) :
    pbnfPullbackCompl op = Q :=
  pbnfFamily_eq_of_quadPoly isCompatible_notP_notQ 0 a₁ a₂ a₃ a₄ op hQ hval

private lemma pbnfHybrid1_eq {a₁ a₂ a₃ a₄ : ZMod 2} {op : Bool → Bool → Bool}
    {Q : MvPolynomial (Fin 2) (ZMod 2)} (hQ : Q = quadPolyLocal a₁ a₂ a₃ a₄)
    (hval : ∀ k : Fin 4,
      a₁ * selectorP 0 k * selectorQ 1 k + a₂ * selectorP 0 k + a₃ * selectorQ 1 k + a₄ =
        BooleanFunction.boolEquivZMod2 (op (binaryInput k).1 (binaryInput k).2) + (1 + 1)) :
    pbnfHybridPQCompl1 op = Q :=
  pbnfFamily_eq_of_quadPoly isCompatible_p_notQ 1 a₁ a₂ a₃ a₄ op hQ hval

private lemma pbnfHybrid0_eq {a₁ a₂ a₃ a₄ : ZMod 2} {op : Bool → Bool → Bool}
    {Q : MvPolynomial (Fin 2) (ZMod 2)} (hQ : Q = quadPolyLocal a₁ a₂ a₃ a₄)
    (hval : ∀ k : Fin 4,
      a₁ * selectorP 0 k * selectorQ 1 k + a₂ * selectorP 0 k + a₃ * selectorQ 1 k + a₄ =
        BooleanFunction.boolEquivZMod2 (op (binaryInput k).1 (binaryInput k).2) + (1 + 0)) :
    pbnfHybridPQCompl0 op = Q :=
  pbnfFamily_eq_of_quadPoly isCompatible_p_notQ 0 a₁ a₂ a₃ a₄ op hQ hval

private lemma qp_0000 : (0 : MvPolynomial (Fin 2) (ZMod 2)) = quadPolyLocal 0 0 0 0 := by
  simp [quadPolyLocal]
private lemma qp_0001 : (1 : MvPolynomial (Fin 2) (ZMod 2)) = quadPolyLocal 0 0 0 1 := by
  simp [quadPolyLocal]
private lemma qp_0100 :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) = quadPolyLocal 0 1 0 0 := by
  simp [quadPolyLocal]
private lemma qp_0101 :
    (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) (ZMod 2)) = quadPolyLocal 0 1 0 1 := by
  simp [quadPolyLocal]
private lemma qp_0010 :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) = quadPolyLocal 0 0 1 0 := by
  simp [quadPolyLocal]
private lemma qp_0011 :
    (MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) (ZMod 2)) = quadPolyLocal 0 0 1 1 := by
  simp [quadPolyLocal]
private lemma qp_0110 :
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 0 1 1 0 := by
  simp [quadPolyLocal]
private lemma qp_0110_fac :
    ((MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 0 1 1 0 := by
  calc ((MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) : MvPolynomial (Fin 2) (ZMod 2))
      = quadPolyLocal 0 1 1 0 + 2 * 1 := by simp [quadPolyLocal]; ring
    _ = quadPolyLocal 0 1 1 0 := by rw [mvPoly_two_eq_zero, zero_mul, add_zero]
private lemma qp_0111 :
    (MvPolynomial.X 0 + MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 0 1 1 1 := by
  simp [quadPolyLocal]
private lemma qp_0111_fac :
    ((MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) + 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 0 1 1 1 := by
  calc ((MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) + 1 : MvPolynomial (Fin 2) (ZMod 2))
      = quadPolyLocal 0 1 1 1 + 2 * 1 := by simp [quadPolyLocal]; ring
    _ = quadPolyLocal 0 1 1 1 := by rw [mvPoly_two_eq_zero, zero_mul, add_zero]
private lemma qp_1000 :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 0 0 0 := by
  simp [quadPolyLocal]
private lemma qp_1001 :
    (MvPolynomial.X 0 * MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 0 0 1 := by
  simp [quadPolyLocal]
private lemma qp_1100 :
    (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 1 0 0 := by
  simp [quadPolyLocal]
private lemma qp_1100_fac :
    (MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 1 0 0 := by
  simp [quadPolyLocal]; ring
private lemma qp_1101 :
    (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 1 0 1 := by
  simp [quadPolyLocal]
private lemma qp_1101_fac :
    (MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) + 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 1 0 1 := by
  simp [quadPolyLocal]; ring
private lemma qp_1010 :
    (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 0 1 0 := by
  simp [quadPolyLocal]
private lemma qp_1010_fac :
    ((MvPolynomial.X 0 + 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 0 1 0 := by
  simp [quadPolyLocal]; ring
private lemma qp_1011 :
    (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 0 1 1 := by
  simp [quadPolyLocal]
private lemma qp_1011_fac :
    ((MvPolynomial.X 0 + 1) * MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 0 1 1 := by
  simp [quadPolyLocal]; ring
private lemma qp_1110 :
    (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (ZMod 2)) = quadPolyLocal 1 1 1 0 := by
  simp [quadPolyLocal]
private lemma qp_1110_fac :
    ((MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 1 1 0 := by
  calc ((MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1 : MvPolynomial (Fin 2) (ZMod 2))
      = quadPolyLocal 1 1 1 0 + 2 * 1 := by simp [quadPolyLocal]; ring
    _ = quadPolyLocal 1 1 1 0 := by rw [mvPoly_two_eq_zero, zero_mul, add_zero]
private lemma qp_1111 :
    (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :
      MvPolynomial (Fin 2) (ZMod 2)) = quadPolyLocal 1 1 1 1 := by
  simp [quadPolyLocal]
private lemma qp_1111_fac :
    ((MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) : MvPolynomial (Fin 2) (ZMod 2)) =
      quadPolyLocal 1 1 1 1 := by
  simp [quadPolyLocal]; ring

/-! ### Complete Section 3 Table: All 19 Rows × 4 Principal Families -/

-- Row 1: `p` (`opP`)
@[simp, grind =] theorem pbnfNormal_opP : pbnfNormal opP = MvPolynomial.X 0 :=
  pbnfNormal_eq qp_0100 (by decide)
@[simp, grind =] theorem pbnfComplement_opP : pbnfComplement opP = MvPolynomial.X 0 + 1 :=
  pbnfComplement_eq qp_0101 (by decide)
@[simp, grind =] theorem pbnfPullback_opP : pbnfPullback opP = MvPolynomial.X 0 + 1 :=
  pbnfPullback_eq qp_0101 (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opP : pbnfPullbackCompl opP = MvPolynomial.X 0 :=
  pbnfPullbackCompl_eq qp_0100 (by decide)

-- Row 2: `p'` (`opNotP`)
@[simp, grind =] theorem pbnfNormal_opNotP : pbnfNormal opNotP = MvPolynomial.X 0 + 1 :=
  pbnfNormal_eq qp_0101 (by decide)
@[simp, grind =] theorem pbnfComplement_opNotP : pbnfComplement opNotP = MvPolynomial.X 0 :=
  pbnfComplement_eq qp_0100 (by decide)
@[simp, grind =] theorem pbnfPullback_opNotP : pbnfPullback opNotP = MvPolynomial.X 0 :=
  pbnfPullback_eq qp_0100 (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opNotP :
    pbnfPullbackCompl opNotP = MvPolynomial.X 0 + 1 := pbnfPullbackCompl_eq qp_0101 (by decide)

-- Row 3: `q` (`opQ`)
@[simp, grind =] theorem pbnfNormal_opQ : pbnfNormal opQ = MvPolynomial.X 1 :=
  pbnfNormal_eq qp_0010 (by decide)
@[simp, grind =] theorem pbnfComplement_opQ : pbnfComplement opQ = MvPolynomial.X 1 + 1 :=
  pbnfComplement_eq qp_0011 (by decide)
@[simp, grind =] theorem pbnfPullback_opQ : pbnfPullback opQ = MvPolynomial.X 1 + 1 :=
  pbnfPullback_eq qp_0011 (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opQ : pbnfPullbackCompl opQ = MvPolynomial.X 1 :=
  pbnfPullbackCompl_eq qp_0010 (by decide)

-- Row 4: `q'` (`opNotQ`)
@[simp, grind =] theorem pbnfNormal_opNotQ : pbnfNormal opNotQ = MvPolynomial.X 1 + 1 :=
  pbnfNormal_eq qp_0011 (by decide)
@[simp, grind =] theorem pbnfComplement_opNotQ : pbnfComplement opNotQ = MvPolynomial.X 1 :=
  pbnfComplement_eq qp_0010 (by decide)
@[simp, grind =] theorem pbnfPullback_opNotQ : pbnfPullback opNotQ = MvPolynomial.X 1 :=
  pbnfPullback_eq qp_0010 (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opNotQ :
    pbnfPullbackCompl opNotQ = MvPolynomial.X 1 + 1 := pbnfPullbackCompl_eq qp_0011 (by decide)

-- Row 5: `¬p` (`fun a _ ↦ uNot a`)
/-- Normal-family PBNF polynomial of unary negation lifted to the first variable (`¬p`). -/
theorem pbnfNormal_uNot_fst : pbnfNormal (fun a _ ↦ uNot a) = MvPolynomial.X 0 + 1 :=
  pbnfNormal_eq qp_0101 (by decide)
/-- Complement-family PBNF polynomial of unary negation lifted to the first variable (`¬p`). -/
theorem pbnfComplement_uNot_fst : pbnfComplement (fun a _ ↦ uNot a) = MvPolynomial.X 0 :=
  pbnfComplement_eq qp_0100 (by decide)
/-- Pullback-family PBNF polynomial of unary negation lifted to the first variable (`¬p`). -/
theorem pbnfPullback_uNot_fst : pbnfPullback (fun a _ ↦ uNot a) = MvPolynomial.X 0 :=
  pbnfPullback_eq qp_0100 (by decide)
/-- Pullback-complement-family PBNF polynomial of unary negation lifted to the first variable
(`¬p`). -/
theorem pbnfPullbackCompl_uNot_fst :
    pbnfPullbackCompl (fun a _ ↦ uNot a) = MvPolynomial.X 0 + 1 :=
  pbnfPullbackCompl_eq qp_0101 (by decide)

-- Row 6: `p ∨ q` (`opOr`)
@[simp, grind =] theorem pbnfNormal_opOr :
    pbnfNormal opOr = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 :=
  pbnfNormal_eq qp_1110 (by decide)
/-- Factored Normal-family polynomial of disjunction: `(p + 1)(q + 1) + 1`. -/
theorem pbnfNormal_opOr_factored :
    pbnfNormal opOr = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfNormal_eq qp_1110_fac (by decide)
@[simp, grind =] theorem pbnfComplement_opOr :
    pbnfComplement opOr =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :=
  pbnfComplement_eq qp_1111 (by decide)
/-- Factored Complement-family polynomial of disjunction: `(p + 1)(q + 1)`. -/
theorem pbnfComplement_opOr_factored :
    pbnfComplement opOr = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) :=
  pbnfComplement_eq qp_1111_fac (by decide)
@[simp, grind =] theorem pbnfPullback_opOr :
    pbnfPullback opOr = MvPolynomial.X 0 * MvPolynomial.X 1 + 1 :=
  pbnfPullback_eq qp_1001 (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opOr :
    pbnfPullbackCompl opOr = MvPolynomial.X 0 * MvPolynomial.X 1 :=
  pbnfPullbackCompl_eq qp_1000 (by decide)

-- Row 7: `p ∧ q` (`opAnd`)
@[simp, grind =] theorem pbnfNormal_opAnd :
    pbnfNormal opAnd = MvPolynomial.X 0 * MvPolynomial.X 1 := pbnfNormal_eq qp_1000 (by decide)
@[simp, grind =] theorem pbnfComplement_opAnd :
    pbnfComplement opAnd = MvPolynomial.X 0 * MvPolynomial.X 1 + 1 :=
  pbnfComplement_eq qp_1001 (by decide)
@[simp, grind =] theorem pbnfPullback_opAnd :
    pbnfPullback opAnd =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :=
  pbnfPullback_eq qp_1111 (by decide)
/-- Factored Pullback-family polynomial of conjunction: `(p + 1)(q + 1)`. -/
theorem pbnfPullback_opAnd_factored :
    pbnfPullback opAnd = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) :=
  pbnfPullback_eq qp_1111_fac (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opAnd :
    pbnfPullbackCompl opAnd =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 :=
  pbnfPullbackCompl_eq qp_1110 (by decide)
/-- Factored Pullback-complement-family polynomial of conjunction: `(p + 1)(q + 1) + 1`. -/
theorem pbnfPullbackCompl_opAnd_factored :
    pbnfPullbackCompl opAnd = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfPullbackCompl_eq qp_1110_fac (by decide)

-- Row 8: `p ⇒ q` (`opImp`)
@[simp, grind =] theorem pbnfNormal_opImp :
    pbnfNormal opImp = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + 1 :=
  pbnfNormal_eq qp_1101 (by decide)
/-- Factored Normal-family polynomial of implication: `p(q + 1) + 1`. -/
theorem pbnfNormal_opImp_factored :
    pbnfNormal opImp = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfNormal_eq qp_1101_fac (by decide)
@[simp, grind =] theorem pbnfComplement_opImp :
    pbnfComplement opImp = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 :=
  pbnfComplement_eq qp_1100 (by decide)
/-- Factored Complement-family polynomial of implication: `p(q + 1)`. -/
theorem pbnfComplement_opImp_factored :
    pbnfComplement opImp = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) :=
  pbnfComplement_eq qp_1100_fac (by decide)
@[simp, grind =] theorem pbnfPullback_opImp :
    pbnfPullback opImp = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 + 1 :=
  pbnfPullback_eq qp_1011 (by decide)
/-- Factored Pullback-family polynomial of implication: `(p + 1)q + 1`. -/
theorem pbnfPullback_opImp_factored :
    pbnfPullback opImp = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 + 1 :=
  pbnfPullback_eq qp_1011_fac (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opImp :
    pbnfPullbackCompl opImp = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 :=
  pbnfPullbackCompl_eq qp_1010 (by decide)
/-- Factored Pullback-complement-family polynomial of implication: `(p + 1)q`. -/
theorem pbnfPullbackCompl_opImp_factored :
    pbnfPullbackCompl opImp = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 :=
  pbnfPullbackCompl_eq qp_1010_fac (by decide)

-- Row 9: `p ⇏ q` (`opNimp`)
@[simp, grind =] theorem pbnfNormal_opNimp :
    pbnfNormal opNimp = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 :=
  pbnfNormal_eq qp_1100 (by decide)
/-- Factored Normal-family polynomial of non-implication: `p(q + 1)`. -/
theorem pbnfNormal_opNimp_factored :
    pbnfNormal opNimp = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) :=
  pbnfNormal_eq qp_1100_fac (by decide)
@[simp, grind =] theorem pbnfComplement_opNimp :
    pbnfComplement opNimp = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + 1 :=
  pbnfComplement_eq qp_1101 (by decide)
/-- Factored Complement-family polynomial of non-implication: `p(q + 1) + 1`. -/
theorem pbnfComplement_opNimp_factored :
    pbnfComplement opNimp = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfComplement_eq qp_1101_fac (by decide)
@[simp, grind =] theorem pbnfPullback_opNimp :
    pbnfPullback opNimp = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 :=
  pbnfPullback_eq qp_1010 (by decide)
/-- Factored Pullback-family polynomial of non-implication: `(p + 1)q`. -/
theorem pbnfPullback_opNimp_factored :
    pbnfPullback opNimp = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 :=
  pbnfPullback_eq qp_1010_fac (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opNimp :
    pbnfPullbackCompl opNimp = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 + 1 :=
  pbnfPullbackCompl_eq qp_1011 (by decide)
/-- Factored Pullback-complement-family polynomial of non-implication: `(p + 1)q + 1`. -/
theorem pbnfPullbackCompl_opNimp_factored :
    pbnfPullbackCompl opNimp = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 + 1 :=
  pbnfPullbackCompl_eq qp_1011_fac (by decide)

-- Row 10: `¬p ⇒ ¬q` (`opInverse`)
@[simp, grind =] theorem pbnfNormal_opInverse :
    pbnfNormal opInverse = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 + 1 :=
  pbnfNormal_eq qp_1011 (by decide)
/-- Factored Normal-family polynomial of Tarski's inverse sentence: `(p + 1)q + 1`. -/
theorem pbnfNormal_opInverse_factored :
    pbnfNormal opInverse = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 + 1 :=
  pbnfNormal_eq qp_1011_fac (by decide)
@[simp, grind =] theorem pbnfComplement_opInverse :
    pbnfComplement opInverse = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 :=
  pbnfComplement_eq qp_1010 (by decide)
/-- Factored Complement-family polynomial of Tarski's inverse sentence: `(p + 1)q`. -/
theorem pbnfComplement_opInverse_factored :
    pbnfComplement opInverse = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 :=
  pbnfComplement_eq qp_1010_fac (by decide)
@[simp, grind =] theorem pbnfPullback_opInverse :
    pbnfPullback opInverse = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + 1 :=
  pbnfPullback_eq qp_1101 (by decide)
/-- Factored Pullback-family polynomial of Tarski's inverse sentence: `p(q + 1) + 1`. -/
theorem pbnfPullback_opInverse_factored :
    pbnfPullback opInverse = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfPullback_eq qp_1101_fac (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opInverse :
    pbnfPullbackCompl opInverse = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 :=
  pbnfPullbackCompl_eq qp_1100 (by decide)
/-- Factored Pullback-complement-family polynomial of Tarski's inverse sentence: `p(q + 1)`. -/
theorem pbnfPullbackCompl_opInverse_factored :
    pbnfPullbackCompl opInverse = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) :=
  pbnfPullbackCompl_eq qp_1100_fac (by decide)

-- Row 11: `p ⇐ q` (`opConv`)
@[simp, grind =] theorem pbnfNormal_opConv :
    pbnfNormal opConv = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 + 1 :=
  pbnfNormal_eq qp_1011 (by decide)
/-- Factored Normal-family polynomial of converse implication: `(p + 1)q + 1`. -/
theorem pbnfNormal_opConv_factored :
    pbnfNormal opConv = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 + 1 :=
  pbnfNormal_eq qp_1011_fac (by decide)
@[simp, grind =] theorem pbnfComplement_opConv :
    pbnfComplement opConv = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 :=
  pbnfComplement_eq qp_1010 (by decide)
/-- Factored Complement-family polynomial of converse implication: `(p + 1)q`. -/
theorem pbnfComplement_opConv_factored :
    pbnfComplement opConv = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 :=
  pbnfComplement_eq qp_1010_fac (by decide)
@[simp, grind =] theorem pbnfPullback_opConv :
    pbnfPullback opConv = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + 1 :=
  pbnfPullback_eq qp_1101 (by decide)
/-- Factored Pullback-family polynomial of converse implication: `p(q + 1) + 1`. -/
theorem pbnfPullback_opConv_factored :
    pbnfPullback opConv = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfPullback_eq qp_1101_fac (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opConv :
    pbnfPullbackCompl opConv = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 :=
  pbnfPullbackCompl_eq qp_1100 (by decide)
/-- Factored Pullback-complement-family polynomial of converse implication: `p(q + 1)`. -/
theorem pbnfPullbackCompl_opConv_factored :
    pbnfPullbackCompl opConv = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) :=
  pbnfPullbackCompl_eq qp_1100_fac (by decide)

-- Row 12: `p ⇍ q` (`opNconv`)
@[simp, grind =] theorem pbnfNormal_opNconv :
    pbnfNormal opNconv = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 :=
  pbnfNormal_eq qp_1010 (by decide)
/-- Factored Normal-family polynomial of converse non-implication: `(p + 1)q`. -/
theorem pbnfNormal_opNconv_factored :
    pbnfNormal opNconv = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 :=
  pbnfNormal_eq qp_1010_fac (by decide)
@[simp, grind =] theorem pbnfComplement_opNconv :
    pbnfComplement opNconv = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 + 1 :=
  pbnfComplement_eq qp_1011 (by decide)
/-- Factored Complement-family polynomial of converse non-implication: `(p + 1)q + 1`. -/
theorem pbnfComplement_opNconv_factored :
    pbnfComplement opNconv = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 + 1 :=
  pbnfComplement_eq qp_1011_fac (by decide)
@[simp, grind =] theorem pbnfPullback_opNconv :
    pbnfPullback opNconv = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 :=
  pbnfPullback_eq qp_1100 (by decide)
/-- Factored Pullback-family polynomial of converse non-implication: `p(q + 1)`. -/
theorem pbnfPullback_opNconv_factored :
    pbnfPullback opNconv = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) :=
  pbnfPullback_eq qp_1100_fac (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opNconv :
    pbnfPullbackCompl opNconv = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + 1 :=
  pbnfPullbackCompl_eq qp_1101 (by decide)
/-- Factored Pullback-complement-family polynomial of converse non-implication: `p(q + 1) + 1`. -/
theorem pbnfPullbackCompl_opNconv_factored :
    pbnfPullbackCompl opNconv = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfPullbackCompl_eq qp_1101_fac (by decide)

-- Row 13: `¬p ⇐ ¬q` (`opContrapositive`)
@[simp, grind =] theorem pbnfNormal_opContrapositive :
    pbnfNormal opContrapositive = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + 1 :=
  pbnfNormal_eq qp_1101 (by decide)
/-- Factored Normal-family polynomial of Tarski's contrapositive sentence: `p(q + 1) + 1`. -/
theorem pbnfNormal_opContrapositive_factored :
    pbnfNormal opContrapositive = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfNormal_eq qp_1101_fac (by decide)
@[simp, grind =] theorem pbnfComplement_opContrapositive :
    pbnfComplement opContrapositive = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 :=
  pbnfComplement_eq qp_1100 (by decide)
/-- Factored Complement-family polynomial of Tarski's contrapositive sentence: `p(q + 1)`. -/
theorem pbnfComplement_opContrapositive_factored :
    pbnfComplement opContrapositive = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) :=
  pbnfComplement_eq qp_1100_fac (by decide)
@[simp, grind =] theorem pbnfPullback_opContrapositive :
    pbnfPullback opContrapositive = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 + 1 :=
  pbnfPullback_eq qp_1011 (by decide)
/-- Factored Pullback-family polynomial of Tarski's contrapositive sentence: `(p + 1)q + 1`. -/
theorem pbnfPullback_opContrapositive_factored :
    pbnfPullback opContrapositive = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 + 1 :=
  pbnfPullback_eq qp_1011_fac (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opContrapositive :
    pbnfPullbackCompl opContrapositive = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 :=
  pbnfPullbackCompl_eq qp_1010 (by decide)
/-- Factored Pullback-complement-family polynomial of Tarski's contrapositive sentence:
`(p + 1)q`. -/
theorem pbnfPullbackCompl_opContrapositive_factored :
    pbnfPullbackCompl opContrapositive = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 :=
  pbnfPullbackCompl_eq qp_1010_fac (by decide)

-- Row 14: `p ↓ q` (`opNor`)
@[simp, grind =] theorem pbnfNormal_opNor :
    pbnfNormal opNor =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :=
  pbnfNormal_eq qp_1111 (by decide)
/-- Factored Normal-family polynomial of joint denial (NOR): `(p + 1)(q + 1)`. -/
theorem pbnfNormal_opNor_factored :
    pbnfNormal opNor = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) :=
  pbnfNormal_eq qp_1111_fac (by decide)
@[simp, grind =] theorem pbnfComplement_opNor :
    pbnfComplement opNor =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 :=
  pbnfComplement_eq qp_1110 (by decide)
/-- Factored Complement-family polynomial of joint denial (NOR): `(p + 1)(q + 1) + 1`. -/
theorem pbnfComplement_opNor_factored :
    pbnfComplement opNor = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfComplement_eq qp_1110_fac (by decide)
@[simp, grind =] theorem pbnfPullback_opNor :
    pbnfPullback opNor = MvPolynomial.X 0 * MvPolynomial.X 1 := pbnfPullback_eq qp_1000 (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opNor :
    pbnfPullbackCompl opNor = MvPolynomial.X 0 * MvPolynomial.X 1 + 1 :=
  pbnfPullbackCompl_eq qp_1001 (by decide)

-- Row 15: `p ↑ q` (`opNand`)
@[simp, grind =] theorem pbnfNormal_opNand :
    pbnfNormal opNand = MvPolynomial.X 0 * MvPolynomial.X 1 + 1 := pbnfNormal_eq qp_1001 (by decide)
@[simp, grind =] theorem pbnfComplement_opNand :
    pbnfComplement opNand = MvPolynomial.X 0 * MvPolynomial.X 1 :=
  pbnfComplement_eq qp_1000 (by decide)
@[simp, grind =] theorem pbnfPullback_opNand :
    pbnfPullback opNand =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 :=
  pbnfPullback_eq qp_1110 (by decide)
/-- Factored Pullback-family polynomial of alternative denial (NAND): `(p + 1)(q + 1) + 1`. -/
theorem pbnfPullback_opNand_factored :
    pbnfPullback opNand = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfPullback_eq qp_1110_fac (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opNand :
    pbnfPullbackCompl opNand =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :=
  pbnfPullbackCompl_eq qp_1111 (by decide)
/-- Factored Pullback-complement-family polynomial of alternative denial (NAND):
`(p + 1)(q + 1)`. -/
theorem pbnfPullbackCompl_opNand_factored :
    pbnfPullbackCompl opNand = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) :=
  pbnfPullbackCompl_eq qp_1111_fac (by decide)

-- Row 16: `p ⇔ q` (`opIff`)
@[simp, grind =] theorem pbnfNormal_opIff :
    pbnfNormal opIff = MvPolynomial.X 0 + MvPolynomial.X 1 + 1 := pbnfNormal_eq qp_0111 (by decide)
/-- Complemented-sum Normal-family expression for biconditional: `(p + 1) + (q + 1) + 1`. -/
theorem pbnfNormal_opIff_factored :
    pbnfNormal opIff = (MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) + 1 :=
  pbnfNormal_eq qp_0111_fac (by decide)
@[simp, grind =] theorem pbnfComplement_opIff :
    pbnfComplement opIff = MvPolynomial.X 0 + MvPolynomial.X 1 :=
  pbnfComplement_eq qp_0110 (by decide)
/-- Complemented-sum Complement-family expression for biconditional: `(p + 1) + (q + 1)`. -/
theorem pbnfComplement_opIff_factored :
    pbnfComplement opIff = (MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) :=
  pbnfComplement_eq qp_0110_fac (by decide)
@[simp, grind =] theorem pbnfPullback_opIff :
    pbnfPullback opIff = MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :=
  pbnfPullback_eq qp_0111 (by decide)
/-- Complemented-sum Pullback-family expression for biconditional: `(p + 1) + (q + 1) + 1`. -/
theorem pbnfPullback_opIff_factored :
    pbnfPullback opIff = (MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) + 1 :=
  pbnfPullback_eq qp_0111_fac (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opIff :
    pbnfPullbackCompl opIff = MvPolynomial.X 0 + MvPolynomial.X 1 :=
  pbnfPullbackCompl_eq qp_0110 (by decide)
/-- Complemented-sum Pullback-complement-family expression for biconditional:
`(p + 1) + (q + 1)`. -/
theorem pbnfPullbackCompl_opIff_factored :
    pbnfPullbackCompl opIff = (MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) :=
  pbnfPullbackCompl_eq qp_0110_fac (by decide)

-- Row 17: `p | q` (`opXor`)
@[simp, grind =] theorem pbnfNormal_opXor :
    pbnfNormal opXor = MvPolynomial.X 0 + MvPolynomial.X 1 := pbnfNormal_eq qp_0110 (by decide)
/-- Complemented-sum Normal-family expression for exclusive disjunction: `(p + 1) + (q + 1)`. -/
theorem pbnfNormal_opXor_factored :
    pbnfNormal opXor = (MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) :=
  pbnfNormal_eq qp_0110_fac (by decide)
@[simp, grind =] theorem pbnfComplement_opXor :
    pbnfComplement opXor = MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :=
  pbnfComplement_eq qp_0111 (by decide)
/-- Complemented-sum Complement-family expression for exclusive disjunction:
`(p + 1) + (q + 1) + 1`. -/
theorem pbnfComplement_opXor_factored :
    pbnfComplement opXor = (MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) + 1 :=
  pbnfComplement_eq qp_0111_fac (by decide)
@[simp, grind =] theorem pbnfPullback_opXor :
    pbnfPullback opXor = MvPolynomial.X 0 + MvPolynomial.X 1 := pbnfPullback_eq qp_0110 (by decide)
/-- Complemented-sum Pullback-family expression for exclusive disjunction: `(p + 1) + (q + 1)`. -/
theorem pbnfPullback_opXor_factored :
    pbnfPullback opXor = (MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) :=
  pbnfPullback_eq qp_0110_fac (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opXor :
    pbnfPullbackCompl opXor = MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :=
  pbnfPullbackCompl_eq qp_0111 (by decide)
/-- Complemented-sum Pullback-complement-family expression for exclusive disjunction:
`(p + 1) + (q + 1) + 1`. -/
theorem pbnfPullbackCompl_opXor_factored :
    pbnfPullbackCompl opXor = (MvPolynomial.X 0 + 1) + (MvPolynomial.X 1 + 1) + 1 :=
  pbnfPullbackCompl_eq qp_0111_fac (by decide)

-- Row 18: `ι₁` (`opOne`)
@[simp, grind =] theorem pbnfNormal_opOne : pbnfNormal opOne = 1 :=
  pbnfNormal_eq qp_0001 (by decide)
@[simp, grind =] theorem pbnfComplement_opOne : pbnfComplement opOne = 0 :=
  pbnfComplement_eq qp_0000 (by decide)
@[simp, grind =] theorem pbnfPullback_opOne : pbnfPullback opOne = 1 :=
  pbnfPullback_eq qp_0001 (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opOne : pbnfPullbackCompl opOne = 0 :=
  pbnfPullbackCompl_eq qp_0000 (by decide)

-- Row 19: `ι₀` (`opZero`)
@[simp, grind =] theorem pbnfNormal_opZero : pbnfNormal opZero = 0 :=
  pbnfNormal_eq qp_0000 (by decide)
@[simp, grind =] theorem pbnfComplement_opZero : pbnfComplement opZero = 1 :=
  pbnfComplement_eq qp_0001 (by decide)
@[simp, grind =] theorem pbnfPullback_opZero : pbnfPullback opZero = 0 :=
  pbnfPullback_eq qp_0000 (by decide)
@[simp, grind =] theorem pbnfPullbackCompl_opZero : pbnfPullbackCompl opZero = 1 :=
  pbnfPullbackCompl_eq qp_0001 (by decide)

/-- In `CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))`, the unreduced cubic polynomial
`(X 0 + 1) * X 0 * X 1` vanishes because `(X 0 + 1) * X 0 = 0` in every Boolean ring. -/
theorem booleanization_mk_compl_mul_X0_mul_X1 :
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
      ((MvPolynomial.X 0 + 1) * MvPolynomial.X 0 * MvPolynomial.X 1) = 0 := by
  simp only [map_mul, map_add, map_one]
  rw [mul_comm (_ + 1), BooleanFunction.mul_add_one_self, zero_mul]

/-- In `CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))`, the unreduced cubic polynomial
`X 0 * (X 0 + 1) * (X 1 + 1)` vanishes because `X 0 * (X 0 + 1) = 0` in every Boolean ring. -/
theorem booleanization_mk_X0_mul_compl_mul_compl :
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
      (MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)) = 0 := by
  simp only [map_mul, map_add, map_one]
  rw [BooleanFunction.mul_add_one_self, zero_mul]

/-- Witness for the $\iota_1$ column-swap note: `pbnfPullback opOne = 1 ≠ 0`. -/
theorem pbnfPullback_opOne_ne_zero : pbnfPullback opOne ≠ 0 := by
  rw [pbnfPullback_opOne]; intro h; have h10 := congrArg (MvPolynomial.eval ![0, 0]) h; simp at h10

/-- Witness for the $\iota_1$ column-swap note: `pbnfPullbackCompl opOne = 0 ≠ 1`. -/
theorem pbnfPullbackCompl_opOne_ne_one : pbnfPullbackCompl opOne ≠ 1 := by
  rw [pbnfPullbackCompl_opOne]; intro h
  have h01 := congrArg (MvPolynomial.eval ![0, 0]) h; simp at h01

/-! ### Hybrid Families `g(p, q', 1)` and `g(p, q', 0)` on `opAnd`, `opOr`, `opImp`, `opIff` -/

@[simp, grind =] theorem pbnfHybridPQCompl1_opAnd :
    pbnfHybridPQCompl1 opAnd = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 :=
  pbnfHybrid1_eq qp_1100 (by decide)
/-- Factored `g(p, q', 1)` polynomial of conjunction: `p(q + 1)`. -/
theorem pbnfHybridPQCompl1_opAnd_factored :
    pbnfHybridPQCompl1 opAnd = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) :=
  pbnfHybrid1_eq qp_1100_fac (by decide)
@[simp, grind =] theorem pbnfHybridPQCompl1_opOr :
    pbnfHybridPQCompl1 opOr = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 + 1 :=
  pbnfHybrid1_eq qp_1011 (by decide)
/-- Factored `g(p, q', 1)` polynomial of disjunction: `(p + 1)q + 1`. -/
theorem pbnfHybridPQCompl1_opOr_factored :
    pbnfHybridPQCompl1 opOr = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 + 1 :=
  pbnfHybrid1_eq qp_1011_fac (by decide)
@[simp, grind =] theorem pbnfHybridPQCompl1_opImp :
    pbnfHybridPQCompl1 opImp = MvPolynomial.X 0 * MvPolynomial.X 1 + 1 :=
  pbnfHybrid1_eq qp_1001 (by decide)
@[simp, grind =] theorem pbnfHybridPQCompl1_opIff :
    pbnfHybridPQCompl1 opIff = MvPolynomial.X 0 + MvPolynomial.X 1 :=
  pbnfHybrid1_eq qp_0110 (by decide)

@[simp, grind =] theorem pbnfHybridPQCompl0_opAnd :
    pbnfHybridPQCompl0 opAnd = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 + 1 :=
  pbnfHybrid0_eq qp_1101 (by decide)
/-- Factored `g(p, q', 0)` polynomial of conjunction: `p(q + 1) + 1`. -/
theorem pbnfHybridPQCompl0_opAnd_factored :
    pbnfHybridPQCompl0 opAnd = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) + 1 :=
  pbnfHybrid0_eq qp_1101_fac (by decide)
@[simp, grind =] theorem pbnfHybridPQCompl0_opOr :
    pbnfHybridPQCompl0 opOr = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 :=
  pbnfHybrid0_eq qp_1010 (by decide)
/-- Factored `g(p, q', 0)` polynomial of disjunction: `(p + 1)q`. -/
theorem pbnfHybridPQCompl0_opOr_factored :
    pbnfHybridPQCompl0 opOr = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 :=
  pbnfHybrid0_eq qp_1010_fac (by decide)
/-- In the hybrid complement family `g(p, q', 0)`, material implication collapses to the pure
monomial `X 0 * X 1`. -/
@[simp, grind =] theorem pbnfHybridPQCompl0_opImp :
    pbnfHybridPQCompl0 opImp = MvPolynomial.X 0 * MvPolynomial.X 1 :=
  pbnfHybrid0_eq qp_1000 (by decide)
@[simp, grind =] theorem pbnfHybridPQCompl0_opIff :
    pbnfHybridPQCompl0 opIff = MvPolynomial.X 0 + MvPolynomial.X 1 + 1 :=
  pbnfHybrid0_eq qp_0111 (by decide)

/-! ### Section 2 Conjugate Sentences Identities in `pbnfNormal` and `pbnfPullbackCompl` -/

/-- Conditional and contrapositive have identical `pbnfNormal` polynomials (`p(q + 1) + 1`). -/
theorem pbnfNormal_opImp_eq_opContrapositive :
    pbnfNormal opImp = pbnfNormal opContrapositive := by
  rw [pbnfNormal_opImp, pbnfNormal_opContrapositive]

/-- Inverse and converse have identical `pbnfNormal` polynomials (`(p + 1)q + 1`). -/
theorem pbnfNormal_opInverse_eq_opConv :
    pbnfNormal opInverse = pbnfNormal opConv := by
  rw [pbnfNormal_opInverse, pbnfNormal_opConv]

/-- Conditional and contrapositive have identical `pbnfPullbackCompl` polynomials (`(p + 1)q`). -/
theorem pbnfPullbackCompl_opImp_eq_opContrapositive :
    pbnfPullbackCompl opImp = pbnfPullbackCompl opContrapositive := by
  rw [pbnfPullbackCompl_opImp, pbnfPullbackCompl_opContrapositive]

/-- Inverse and converse have identical `pbnfPullbackCompl` polynomials (`p(q + 1)`). -/
theorem pbnfPullbackCompl_opInverse_eq_opConv :
    pbnfPullbackCompl opInverse = pbnfPullbackCompl opConv := by
  rw [pbnfPullbackCompl_opInverse, pbnfPullbackCompl_opConv]

/-- Conditional-converse biconditional factorization in Booleanized PBNF:
`(p(q + 1) + 1)((p + 1)q + 1) ≡ p + q + 1`. -/
theorem booleanization_pbnfNormal_opImp_mul_opConv :
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
        (pbnfNormal opImp * pbnfNormal opConv) =
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) (pbnfNormal opIff) := by
  rw [← booleanization_pbnfNormal_and_pointwise]
  congr 2; ext a b; exact (opIff_eq_opImp_and_opConv a b).symm

/-- Conditional-inverse biconditional factorization in Booleanized PBNF. -/
theorem booleanization_pbnfNormal_opImp_mul_opInverse :
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
        (pbnfNormal opImp * pbnfNormal opInverse) =
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) (pbnfNormal opIff) := by
  rw [pbnfNormal_opInverse_eq_opConv, booleanization_pbnfNormal_opImp_mul_opConv]

/-- Contrapositive-converse biconditional factorization in Booleanized PBNF. -/
theorem booleanization_pbnfNormal_opContrapositive_mul_opConv :
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
        (pbnfNormal opContrapositive * pbnfNormal opConv) =
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) (pbnfNormal opIff) := by
  rw [← pbnfNormal_opImp_eq_opContrapositive, booleanization_pbnfNormal_opImp_mul_opConv]

/-- Contrapositive-inverse biconditional factorization in Booleanized PBNF. -/
theorem booleanization_pbnfNormal_opContrapositive_mul_opInverse :
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
        (pbnfNormal opContrapositive * pbnfNormal opInverse) =
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) (pbnfNormal opIff) := by
  rw [← pbnfNormal_opImp_eq_opContrapositive, pbnfNormal_opInverse_eq_opConv,
    booleanization_pbnfNormal_opImp_mul_opConv]

/-! ### Section 5: First PBNF Theorem (String Arithmetic and Normal-Family Symbol Algebra) -/

/-- Row `(1)` string arithmetic: `(1100)(1010) = 1000`. -/
theorem firstPBNF_row1_string :
    binaryOpNumberString opP * binaryOpNumberString opQ = binaryOpNumberString opAnd := by
  rw [binaryOpNumberString_opP, binaryOpNumberString_opQ, binaryOpNumberString_opAnd]; decide
/-- Row `(1)` PBNF symbol product: `pbnfNormal opP * pbnfNormal opQ = pbnfNormal opAnd` (`pq`). -/
theorem firstPBNF_row1_poly : pbnfNormal opP * pbnfNormal opQ = pbnfNormal opAnd := by
  rw [pbnfNormal_opP, pbnfNormal_opQ, pbnfNormal_opAnd]

/-- Row `(2_p)` string arithmetic: `1100 + 1111 = 0011`. -/
theorem firstPBNF_row2p_string :
    binaryOpNumberString opP + binaryOpNumberString opOne = binaryOpNumberString opNotP := by
  rw [binaryOpNumberString_opP, binaryOpNumberString_opOne, binaryOpNumberString_opNotP]; decide
/-- Row `(2_p)` PBNF symbol complement: `pbnfNormal opP + 1 = pbnfNormal opNotP` (`p + 1`). -/
theorem firstPBNF_row2p_poly : pbnfNormal opP + 1 = pbnfNormal opNotP := by
  rw [pbnfNormal_opP, pbnfNormal_opNotP]

/-- Row `(2_q)` string arithmetic: `1010 + 1111 = 0101`. -/
theorem firstPBNF_row2q_string :
    binaryOpNumberString opQ + binaryOpNumberString opOne = binaryOpNumberString opNotQ := by
  rw [binaryOpNumberString_opQ, binaryOpNumberString_opOne, binaryOpNumberString_opNotQ]; decide
/-- Row `(2_q)` PBNF symbol complement: `pbnfNormal opQ + 1 = pbnfNormal opNotQ` (`q + 1`). -/
theorem firstPBNF_row2q_poly : pbnfNormal opQ + 1 = pbnfNormal opNotQ := by
  rw [pbnfNormal_opQ, pbnfNormal_opNotQ]

/-- Row `(3)` string arithmetic: `1100 + 1010 + 1000 = 1110`. -/
theorem firstPBNF_row3_string :
    binaryOpNumberString opP + binaryOpNumberString opQ + binaryOpNumberString opAnd =
      binaryOpNumberString opOr := by
  rw [binaryOpNumberString_opP, binaryOpNumberString_opQ, binaryOpNumberString_opAnd,
    binaryOpNumberString_opOr]; decide
/-- Row `(3)` PBNF symbol sum:
`pbnfNormal opP + pbnfNormal opQ + pbnfNormal opAnd = pbnfNormal opOr` (`(p + 1)(q + 1) + 1`). -/
theorem firstPBNF_row3_poly :
    pbnfNormal opP + pbnfNormal opQ + pbnfNormal opAnd = pbnfNormal opOr := by
  rw [pbnfNormal_opP, pbnfNormal_opQ, pbnfNormal_opAnd, pbnfNormal_opOr]; ring

/-- Row `(4)` string arithmetic: `1000 + 1100 + 1111 = 1011`. -/
theorem firstPBNF_row4_string :
    binaryOpNumberString opAnd + binaryOpNumberString opP + binaryOpNumberString opOne =
      binaryOpNumberString opImp := by
  rw [binaryOpNumberString_opAnd, binaryOpNumberString_opP, binaryOpNumberString_opOne,
    binaryOpNumberString_opImp]; decide
/-- Row `(4)` PBNF symbol sum:
`pbnfNormal opAnd + pbnfNormal opP + 1 = pbnfNormal opImp` (`p(q + 1) + 1`). -/
theorem firstPBNF_row4_poly : pbnfNormal opAnd + pbnfNormal opP + 1 = pbnfNormal opImp := by
  rw [pbnfNormal_opAnd, pbnfNormal_opP, pbnfNormal_opImp]

/-- Row `(5)` string arithmetic: `1000 + 1010 + 1111 = 1101`. -/
theorem firstPBNF_row5_string :
    binaryOpNumberString opAnd + binaryOpNumberString opQ + binaryOpNumberString opOne =
      binaryOpNumberString opConv := by
  rw [binaryOpNumberString_opAnd, binaryOpNumberString_opQ, binaryOpNumberString_opOne,
    binaryOpNumberString_opConv]; decide
/-- Row `(5)` PBNF symbol sum:
`pbnfNormal opAnd + pbnfNormal opQ + 1 = pbnfNormal opConv` (`(p + 1)q + 1`). -/
theorem firstPBNF_row5_poly : pbnfNormal opAnd + pbnfNormal opQ + 1 = pbnfNormal opConv := by
  rw [pbnfNormal_opAnd, pbnfNormal_opQ, pbnfNormal_opConv]

/-- Row `(6)` string arithmetic: `(1011)(1101) = 1001`. -/
theorem firstPBNF_row6_string :
    binaryOpNumberString opImp * binaryOpNumberString opConv = binaryOpNumberString opIff := by
  rw [binaryOpNumberString_opImp, binaryOpNumberString_opConv, binaryOpNumberString_opIff]; decide
/-- Row `(6)` PBNF symbol sum: `pbnfNormal opP + pbnfNormal opQ + 1 = pbnfNormal opIff`
(`p + q + 1`). -/
theorem firstPBNF_row6_poly : pbnfNormal opP + pbnfNormal opQ + 1 = pbnfNormal opIff := by
  rw [pbnfNormal_opP, pbnfNormal_opQ, pbnfNormal_opIff]

/-- Row `(7)` string arithmetic: `(1100)(1010) + 1111 = 0111`. -/
theorem firstPBNF_row7_string :
    binaryOpNumberString opP * binaryOpNumberString opQ + binaryOpNumberString opOne =
      binaryOpNumberString opNand := by
  rw [binaryOpNumberString_opP, binaryOpNumberString_opQ, binaryOpNumberString_opOne,
    binaryOpNumberString_opNand]; decide
/-- Row `(7)` PBNF symbol expression:
`pbnfNormal opP * pbnfNormal opQ + 1 = pbnfNormal opNand` (`pq + 1`). -/
theorem firstPBNF_row7_poly : pbnfNormal opP * pbnfNormal opQ + 1 = pbnfNormal opNand := by
  rw [pbnfNormal_opP, pbnfNormal_opQ, pbnfNormal_opNand]

/-- Row `(8)` string arithmetic: `1110 + 1111 = 0001`. -/
theorem firstPBNF_row8_string :
    binaryOpNumberString opOr + binaryOpNumberString opOne = binaryOpNumberString opNor := by
  rw [binaryOpNumberString_opOr, binaryOpNumberString_opOne, binaryOpNumberString_opNor]; decide
/-- Row `(8)` PBNF symbol complement: `pbnfNormal opOr + 1 = pbnfNormal opNor`
(`(p + 1)(q + 1)`). -/
theorem firstPBNF_row8_poly : pbnfNormal opOr + 1 = pbnfNormal opNor := by
  rw [pbnfNormal_opOr, pbnfNormal_opNor]

/-- Row `(9)` string arithmetic: `1100 + 1010 = 0110`. -/
theorem firstPBNF_row9_string :
    binaryOpNumberString opP + binaryOpNumberString opQ = binaryOpNumberString opXor := by
  rw [binaryOpNumberString_opP, binaryOpNumberString_opQ, binaryOpNumberString_opXor]; decide
/-- Row `(9)` PBNF symbol sum: `pbnfNormal opP + pbnfNormal opQ = pbnfNormal opXor` (`p + q`). -/
theorem firstPBNF_row9_poly : pbnfNormal opP + pbnfNormal opQ = pbnfNormal opXor := by
  rw [pbnfNormal_opP, pbnfNormal_opQ, pbnfNormal_opXor]

/-- Adding the Normal-family polynomials of disjunction and joint denial recovers the tautology
symbol `1`: `((p + 1)(q + 1) + 1) + (p + 1)(q + 1) = 1`. -/
theorem pbnfNormal_opOr_add_opNor : pbnfNormal opOr + pbnfNormal opNor = 1 := by
  rw [pbnfNormal_opOr_factored, pbnfNormal_opNor_factored]
  rw [add_assoc, add_comm 1 _, ← add_assoc, mvPoly_add_self, zero_add]

end FamilyTables

end Papers.arxiv_2602_06272
