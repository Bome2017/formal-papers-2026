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

public import PaperLib.Logic.Propositional.Duality
public import Papers.arxiv_2602_06272.Operators

/-!
# Linear and Quadratic PBNF Houses, Dual Selector Spaces, and Family Tables

Formalizes the linear polynomial house $\mathcal{B}_1$ and its Klein four-group symmetry, the
quadratic polynomial house $\mathcal{H}$ as a canonical Boolean ring and its four Disjunctive
Boolean Normal Form (DBNF) minterm particles, the $24$ compatible selector pairs and $48$ dual
PBNF spaces, the intrinsic PBNF family bijections $g$ and fibers $g^{-1}$, the four principal and
two hybrid binary PBNF families and their `BooleanFunction.polyInputPullback` duality laws, Tarski's
conjugate-sentence polynomials, and the First Polynomial Boolean Normal Form Theorem from Pelle
Brooke Borgeke, *"PBNF-transform as a formulation of Propositional Calculus, I"*
(`arXiv:2602.06272v1`).

## Main declarations

- **Characteristic-2 multilinear polynomial closure helpers**: `isMultilinearPoly_zero`,
  `isMultilinearPoly_C`, `isMultilinearPoly_one`, `isMultilinearPoly_X`, `isMultilinearPoly_add`,
  `isMultilinearPoly_neg`, `isMultilinearPoly_sub`, `isMultilinearPoly_C_mul`,
  `isMultilinearPoly_nsmul`, `isMultilinearPoly_zsmul`, `linPoly`, `isMultilinearPoly_linPoly`,
  `quadPoly`, `isMultilinearPoly_quadPoly`.
- **Linear house $\mathcal{B}_1$ and Klein four-group symmetry**: `LinearHouse`,
  `isMultilinearPoly_fin1_iff`, `isMultilinearPoly_fin1_iff_cases`, `linearHouse_add_self`,
  `linearHouseAddEquivKlein4`, `card_linearHouse`, `unaryPBNFEquiv`, `eval_unaryPBNFEquiv`,
  `unaryPBNFEquiv_add_one`, `unaryPBNFEquiv_uNot_comp`, `aeval_shift_unaryPBNFEquiv`,
  `littleNormalFamily`, `littleComplementFamily`, `littlePullbackFamily`,
  `littlePullbackComplFamily`, `littlePullbackFamily_eq_polyInputPullback`,
  `littlePullbackComplFamily_eq_polyInputPullback_add_one`.
- **Quadratic house $\mathcal{H}$ and DBNF minterm particles**: `QuadraticHouse`,
  `instBooleanRingQuadraticHouse`, `QuadraticHouse.val_mul`, `isMultilinearPoly_fin2_iff`,
  `quadraticPoly_coeff_unique`, `quadraticHouse_add_self`, `quadraticHouseAddEquivFin4`,
  `card_quadraticHouse`, `quadraticHouseRingEquivBooleanization`,
  `quadraticHouseEquivBooleanization`, `particlePQ`, `particlePNotQ`, `particleNotPQ`,
  `particleNotPNotQ`, `particlePQ_eq_mintermPoly`, `particlePNotQ_eq_mintermPoly`,
  `particleNotPQ_eq_mintermPoly`, `particleNotPNotQ_eq_mintermPoly`, `sum_particles_eq_one`,
  `particlePQ_add_particlePNotQ_add_particleNotPQ`, `polyInputPullback_not_or_eq_and`,
  `particlePQ_add_particleNotPNotQ`, `particlePNotQ_add_particleNotPQ`.
- **Compatible selector pairs and dual PBNF spaces**: `IsCompatibleSelectorPair`,
  `isCompatibleSelectorPair_iff_bijective`, `card_compatibleSelectorPairs`, `DualPBNFSpace`,
  `baseDualSpace`, `card_dualPBNFSpace`, `card_erase_baseDualSpace`.
- **Intrinsic PBNF transform, fibers, principal and hybrid families**:
  `selectorPairEquiv`, `pbnfFamilyEquiv`, `eval_pbnfFamilyEquiv`, `pbnfFiber`,
  `pbnfFamilyEquiv_add_one`, `pbnfFamilyEquiv_not`, `isCompatible_p_q`, `isCompatible_notP_notQ`,
  `isCompatible_p_notQ`, `isCompatible_notP_q`, `pbnfNormalEquiv`, `pbnfComplementEquiv`,
  `pbnfPullbackEquiv`, `pbnfPullbackComplEquiv`, `pbnfNormal`, `pbnfComplement`, `pbnfPullback`,
  `pbnfPullbackCompl`, `pbnfHybridPQCompl1`, `pbnfHybridPQCompl0`,
  `pbnfPullback_eq_polyInputPullback`, `pbnfPullbackCompl_eq_polyInputPullback_add_one`,
  `pbnfPullbackCompl_eq_pbnfNormal_binaryOpDual`.

## Source correspondence

`arXiv:2602.06272v1`:
- **Section 1 (*Introduction: Fundamentals*, Equations (1.1)--(1.5))**:
  - DBNF-to-PBNF conjunction/disjunction transform and quadratic house protocol:
    `particlePQ_add_particlePNotQ_add_particleNotPQ`, `QuadraticHouse`,
    `isMultilinearPoly_fin2_iff`, `pbnfFamilyEquiv`, `pbnfFiber`.
- **Section 2 (*Operators as arguments for the PBNF-transform*, Equations (2.4)--(2.10),
  Remark 2.2)**:
  - Singular operator linear polynomial protocol: `LinearHouse`, `unaryPBNFEquiv`,
    `eval_unaryPBNFEquiv`.
  - Biconditional DBNF transform: `particlePQ_add_particleNotPNotQ`.
- **Section 3 (*The polynomial families in the House of PBNF*, Equations (3.1)--(3.9), Remark 3.1,
  Definition 3.2)**:
  - Four little linear families $f(p, 1), f(p, 0), f(p', 1), f(p', 0)$: `littleNormalFamily`,
    `littleComplementFamily`, `littlePullbackFamily`, `littlePullbackComplFamily`,
    `littlePullbackFamily_eq_polyInputPullback`,
    `littlePullbackComplFamily_eq_polyInputPullback_add_one`.
  - Compatible selector pairs ($24$) and dual PBNF spaces ($48 = 47 + 1$):
    `IsCompatibleSelectorPair`, `card_compatibleSelectorPairs`, `DualPBNFSpace`,
    `card_dualPBNFSpace`, `card_erase_baseDualSpace`.
  - Four DBNF minterm particles, Definition 3.2 De Morgan identity, and canonical PBNF bijection:
    `particlePQ`..`particleNotPNotQ`, `polyInputPullback_not_or_eq_and`, `pbnfFamilyEquiv`,
    `quadraticHouseRingEquivBooleanization`, `quadraticHouseEquivBooleanization`, `pbnfNormal`,
    `pbnfComplement`, `pbnfPullback`, `pbnfPullbackCompl`, `pbnfPullback_eq_polyInputPullback`,
    `pbnfPullbackCompl_eq_polyInputPullback_add_one`, `pbnfHybridPQCompl1`,
    `pbnfHybridPQCompl0`.
- **Section 4 (*The Extended Calculus of Statements*, Definition 4.7)**:
  - Quadratic Boolean ring and linear Boolean group: `QuadraticHouse`,
    `instBooleanRingQuadraticHouse`, `quadraticHouseRingEquivBooleanization`,
    `quadraticHouseEquivBooleanization`, `LinearHouse`, `linearHouseAddEquivKlein4`.
- **Section 5 (*Linearity and proof of the first Polynomial Normal Form Theorem*, Equations
  (5.3)--(5.7), Theorem 5.5)**:
  - Klein four-group symmetry on $\mathcal{B}_1$, fiber $g^{-1}$, and DBNF XOR sum:
    `linearHouseAddEquivKlein4`, `pbnfFiber`, `particlePNotQ_add_particleNotPQ`.
  - Explicit evaluations for all 19 operators $\times$ 4 principal families, hybrid families,
    conjugate sentences, the Section 3 $\iota_1/\iota_0$ column-swap discrepancy, and Theorem 5.5
    rows `(1)`--`(9)` are proved in `Papers.«arxiv-2602.06272».FamilyTables`.

## Formalization notes

None directly in this module (the Section 3 table $\iota_1/\iota_0$ constant-row column swap is
formalized in `Papers.«arxiv-2602.06272».FamilyTables` and `Papers.«arxiv-2602.06272».Errata`). -/

@[expose] public section

namespace Papers.arxiv_2602_06272

/-! ### Characteristic-2 Multilinear Polynomial Helpers -/

section MultilinearHelpers

private lemma mvPoly_two_eq_zero {σ : Type*} : (2 : MvPolynomial σ (ZMod 2)) = 0 := by
  rw [← map_ofNat MvPolynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma mvPoly_add_self {σ : Type*} (P : MvPolynomial σ (ZMod 2)) : P + P = 0 := by
  rw [← two_mul, mvPoly_two_eq_zero, zero_mul]

private lemma neg_eq_self_mvPoly {σ : Type*} (P : MvPolynomial σ (ZMod 2)) : -P = P :=
  neg_eq_iff_add_eq_zero.mpr (mvPoly_add_self P)

/-- The zero polynomial over `ZMod 2` is multilinear. -/
lemma isMultilinearPoly_zero {σ : Type*} :
    BooleanFunction.IsMultilinearPoly (0 : MvPolynomial σ (ZMod 2)) := by
  rw [BooleanFunction.isMultilinearPoly_iff]; intro m hm; simp at hm

/-- Every constant polynomial `MvPolynomial.C c` over `ZMod 2` is multilinear. -/
lemma isMultilinearPoly_C {σ : Type*} (c : ZMod 2) :
    BooleanFunction.IsMultilinearPoly (MvPolynomial.C c : MvPolynomial σ (ZMod 2)) := by
  rw [BooleanFunction.isMultilinearPoly_iff]; intro m hm i
  rw [MvPolynomial.C_apply] at hm
  have hm0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm0; simp

/-- The constant polynomial `1` over `ZMod 2` is multilinear. -/
lemma isMultilinearPoly_one {σ : Type*} :
    BooleanFunction.IsMultilinearPoly (1 : MvPolynomial σ (ZMod 2)) :=
  MvPolynomial.C_1 (R := ZMod 2) (σ := σ) ▸ isMultilinearPoly_C 1

/-- Every coordinate variable `MvPolynomial.X j` over `ZMod 2` is multilinear. -/
lemma isMultilinearPoly_X {σ : Type*} (j : σ) :
    BooleanFunction.IsMultilinearPoly (MvPolynomial.X j : MvPolynomial σ (ZMod 2)) := by
  classical
  rw [BooleanFunction.isMultilinearPoly_iff]; intro m hm i
  rw [MvPolynomial.X] at hm
  have hm1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm1; rw [Finsupp.single_apply]; split_ifs <;> omega

private lemma isMultilinearPoly_X0_mul_X1 :
    BooleanFunction.IsMultilinearPoly
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) := by
  rw [BooleanFunction.isMultilinearPoly_iff]; intro m hm i
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at hm
  have hm1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm1; fin_cases i <;> simp

/-- Multilinear polynomials over `ZMod 2` are closed under addition. -/
lemma isMultilinearPoly_add {σ : Type*} {P Q : MvPolynomial σ (ZMod 2)}
    (hP : BooleanFunction.IsMultilinearPoly P) (hQ : BooleanFunction.IsMultilinearPoly Q) :
    BooleanFunction.IsMultilinearPoly (P + Q) := by
  classical
  rw [BooleanFunction.isMultilinearPoly_iff] at hP hQ ⊢; intro m hm i
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
    (fun h ↦ hP m h i) (fun h ↦ hQ m h i)

/-- Multilinear polynomials over `ZMod 2` are closed under negation. -/
lemma isMultilinearPoly_neg {σ : Type*} {P : MvPolynomial σ (ZMod 2)}
    (hP : BooleanFunction.IsMultilinearPoly P) : BooleanFunction.IsMultilinearPoly (-P) := by
  rwa [neg_eq_self_mvPoly]

/-- Multilinear polynomials over `ZMod 2` are closed under subtraction. -/
lemma isMultilinearPoly_sub {σ : Type*} {P Q : MvPolynomial σ (ZMod 2)}
    (hP : BooleanFunction.IsMultilinearPoly P) (hQ : BooleanFunction.IsMultilinearPoly Q) :
    BooleanFunction.IsMultilinearPoly (P - Q) := by
  rw [sub_eq_add_neg]; exact isMultilinearPoly_add hP (isMultilinearPoly_neg hQ)

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Left-multiplying a multilinear polynomial over `ZMod 2` by `MvPolynomial.C c` preserves
multilinearity. -/
lemma isMultilinearPoly_C_mul {σ : Type*} (c : ZMod 2) {P : MvPolynomial σ (ZMod 2)}
    (hP : BooleanFunction.IsMultilinearPoly P) :
    BooleanFunction.IsMultilinearPoly (MvPolynomial.C c * P) := by
  rcases zmod2_cases c with rfl | rfl
  · rw [map_zero, zero_mul]; exact isMultilinearPoly_zero
  · rw [map_one, one_mul]; exact hP

/-- Multilinear polynomials over `ZMod 2` are closed under `ℕ`-scalar multiplication. -/
lemma isMultilinearPoly_nsmul {σ : Type*} (n : ℕ) {P : MvPolynomial σ (ZMod 2)}
    (hP : BooleanFunction.IsMultilinearPoly P) : BooleanFunction.IsMultilinearPoly (n • P) := by
  induction n with
  | zero => rw [zero_smul]; exact isMultilinearPoly_zero
  | succ n ih => rw [succ_nsmul]; exact isMultilinearPoly_add ih hP

/-- Multilinear polynomials over `ZMod 2` are closed under `ℤ`-scalar multiplication. -/
lemma isMultilinearPoly_zsmul {σ : Type*} (z : ℤ) {P : MvPolynomial σ (ZMod 2)}
    (hP : BooleanFunction.IsMultilinearPoly P) : BooleanFunction.IsMultilinearPoly (z • P) := by
  cases z with
  | ofNat n => simpa using isMultilinearPoly_nsmul n hP
  | negSucc n =>
    rw [negSucc_zsmul]; exact isMultilinearPoly_neg (isMultilinearPoly_nsmul (n + 1) hP)

private lemma zmod2_flip_involutive (b : Bool) (x : ZMod 2) :
    (if b then (if b then x + 1 else x) + 1 else (if b then x + 1 else x)) = x := by
  cases b <;> simp [BooleanFunction.add_one_add_one]

private lemma zmod2_add_cancel_right (a b : ZMod 2) : (a + b) + b = a := by
  rw [add_assoc, BooleanRing.add_self, add_zero]

end MultilinearHelpers

/-! ### Part 1: Linear House `B_1` (`j = 1`) and Klein 4-Group Symmetry -/

section LinearHouse

/-- The linear polynomial house $\mathcal{B}_1$ of multilinear polynomials in one variable over
$\mathbb{Z}_2$, consisting of `{0, X 0, X 0 + 1, 1}`. -/
def LinearHouse : Type :=
  { P : MvPolynomial (Fin 1) (ZMod 2) // BooleanFunction.IsMultilinearPoly P }
lemma linearHouse_def :
    LinearHouse = { P : MvPolynomial (Fin 1) (ZMod 2) // BooleanFunction.IsMultilinearPoly P } :=
  rfl

/-- Extensionality for `LinearHouse`. -/
@[ext] theorem LinearHouse.ext {P Q : LinearHouse} (h : P.1 = Q.1) : P = Q := Subtype.ext h

/-- Zero element `0` of `LinearHouse`. -/
noncomputable instance instZeroLinearHouse : Zero LinearHouse := ⟨⟨0, isMultilinearPoly_zero⟩⟩
/-- Constant-one polynomial `1` in `LinearHouse`. -/
noncomputable instance instOneLinearHouse : One LinearHouse := ⟨⟨1, isMultilinearPoly_one⟩⟩
/-- Pointwise polynomial addition on `LinearHouse`. -/
noncomputable instance instAddLinearHouse : Add LinearHouse :=
  ⟨fun P Q ↦ ⟨P.1 + Q.1, isMultilinearPoly_add P.2 Q.2⟩⟩
/-- Negation on `LinearHouse` (equal to the identity in characteristic `2`). -/
noncomputable instance instNegLinearHouse : Neg LinearHouse :=
  ⟨fun P ↦ ⟨-P.1, isMultilinearPoly_neg P.2⟩⟩
/-- Subtraction on `LinearHouse`. -/
noncomputable instance instSubLinearHouse : Sub LinearHouse :=
  ⟨fun P Q ↦ ⟨P.1 - Q.1, isMultilinearPoly_sub P.2 Q.2⟩⟩
/-- Natural-number scalar multiplication on `LinearHouse`. -/
noncomputable instance instSMulNatLinearHouse : SMul ℕ LinearHouse :=
  ⟨fun n P ↦ ⟨n • P.1, isMultilinearPoly_nsmul n P.2⟩⟩
/-- Integer scalar multiplication on `LinearHouse`. -/
noncomputable instance instSMulIntLinearHouse : SMul ℤ LinearHouse :=
  ⟨fun z P ↦ ⟨z • P.1, isMultilinearPoly_zsmul z P.2⟩⟩

@[simp, grind =] lemma LinearHouse.val_zero : (0 : LinearHouse).1 = 0 := rfl
@[simp, grind =] lemma LinearHouse.val_one : (1 : LinearHouse).1 = 1 := rfl
@[simp, grind =] lemma LinearHouse.val_add (P Q : LinearHouse) : (P + Q).1 = P.1 + Q.1 := rfl
@[simp, grind =] lemma LinearHouse.val_neg (P : LinearHouse) : (-P).1 = -P.1 := rfl
@[simp, grind =] lemma LinearHouse.val_sub (P Q : LinearHouse) : (P - Q).1 = P.1 - Q.1 := rfl

/-- Canonical `AddCommGroup` structure on `LinearHouse`. -/
noncomputable instance instAddCommGroupLinearHouse : AddCommGroup LinearHouse :=
  Subtype.val_injective.addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Classical decidable equality on `LinearHouse`. -/
noncomputable instance instDecidableEqLinearHouse : DecidableEq LinearHouse :=
  Classical.decEq LinearHouse

/-- Affine-linear polynomial `a₁ * X 0 + a₀` in `MvPolynomial (Fin 1) (ZMod 2)`. -/
noncomputable def linPoly (a₁ a₀ : ZMod 2) : MvPolynomial (Fin 1) (ZMod 2) :=
  MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C a₀

lemma linPoly_def (a₁ a₀ : ZMod 2) :
    linPoly a₁ a₀ = MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C a₀ := rfl

/-- Every affine-linear polynomial `linPoly a₁ a₀` over `ZMod 2` is multilinear. -/
lemma isMultilinearPoly_linPoly (a₁ a₀ : ZMod 2) :
    BooleanFunction.IsMultilinearPoly (linPoly a₁ a₀) :=
  isMultilinearPoly_add (isMultilinearPoly_C_mul a₁ (isMultilinearPoly_X 0))
    (isMultilinearPoly_C a₀)

private lemma eval_linPoly (a₁ a₀ : ZMod 2) (x : Fin 1 → ZMod 2) :
    MvPolynomial.eval x (linPoly a₁ a₀) = a₁ * x 0 + a₀ := by
  simp [linPoly]

private lemma linPoly_mobius_eval (P : MvPolynomial (Fin 1) (ZMod 2)) (x : Fin 1 → ZMod 2) :
    MvPolynomial.eval x
        (linPoly (MvPolynomial.eval ![1] P + MvPolynomial.eval ![0] P) (MvPolynomial.eval ![0] P)) =
      MvPolynomial.eval x P := by
  rw [eval_linPoly]
  have hx : x = ![x 0] := by ext i; fin_cases i; rfl
  conv_rhs => rw [hx]
  rcases zmod2_cases (x 0) with h | h <;> rw [h]
  · simp
  · simp [zmod2_add_cancel_right]

/-- A polynomial in `MvPolynomial (Fin 1) (ZMod 2)` is multilinear if and only if it is affine
linear of the form `C a₁ * X 0 + C a₀` with `a₁, a₀ : ZMod 2`. -/
theorem isMultilinearPoly_fin1_iff (P : MvPolynomial (Fin 1) (ZMod 2)) :
    BooleanFunction.IsMultilinearPoly P ↔
      ∃ a₁ a₀ : ZMod 2, P = MvPolynomial.C a₁ * MvPolynomial.X 0 + MvPolynomial.C a₀ := by
  refine ⟨fun hP ↦ ?_, fun ⟨a₁, a₀, hEq⟩ ↦ hEq ▸ isMultilinearPoly_linPoly a₁ a₀⟩
  refine ⟨MvPolynomial.eval ![1] P + MvPolynomial.eval ![0] P, MvPolynomial.eval ![0] P, ?_⟩
  exact BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq hP (isMultilinearPoly_linPoly _ _)
    fun x ↦ (linPoly_mobius_eval P x).symm

/-- Explicit four-element enumeration of multilinear polynomials in one variable over `ZMod 2`:
`{0, X 0, X 0 + 1, 1}`. -/
theorem isMultilinearPoly_fin1_iff_cases (P : MvPolynomial (Fin 1) (ZMod 2)) :
    BooleanFunction.IsMultilinearPoly P ↔
      P = 0 ∨ P = MvPolynomial.X 0 ∨ P = MvPolynomial.X 0 + 1 ∨ P = 1 := by
  rw [isMultilinearPoly_fin1_iff]
  refine ⟨fun ⟨a₁, a₀, hP⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases a₀ with rfl | rfl
    · exact Or.inl (by simpa using hP)
    · exact Or.inr (Or.inr (Or.inr (by simpa using hP)))
    · exact Or.inr (Or.inl (by simpa using hP))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hP)))
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨1, 1, by simp⟩
    · exact ⟨0, 1, by simp⟩

/-- Every element of `LinearHouse` has order at most `2` under addition: `P + P = 0`. -/
@[simp, grind =]
theorem linearHouse_add_self (P : LinearHouse) : P + P = 0 :=
  LinearHouse.ext (mvPoly_add_self P.1)

/-- Explicit Klein four-group isomorphism `LinearHouse ≃+ ZMod 2 × ZMod 2` extracting the linear
and constant coefficients `(a₁, a₀)` of `C a₁ * X 0 + C a₀`. -/
noncomputable def linearHouseAddEquivKlein4 : LinearHouse ≃+ ZMod 2 × ZMod 2 where
  toFun P := (MvPolynomial.eval ![1] P.1 + MvPolynomial.eval ![0] P.1, MvPolynomial.eval ![0] P.1)
  invFun p := ⟨linPoly p.1 p.2, isMultilinearPoly_linPoly p.1 p.2⟩
  left_inv P := by
    ext1
    exact BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_linPoly _ _) P.2
      (linPoly_mobius_eval P.1)
  right_inv p := by
    rcases p with ⟨a₁, a₀⟩
    ext <;> dsimp only <;> rw [eval_linPoly]
    · rw [eval_linPoly]; simp [zmod2_add_cancel_right]
    · simp
  map_add' P Q := by
    ext
    · simp only [LinearHouse.val_add, map_add, Prod.fst_add]; ring
    · simp only [LinearHouse.val_add, map_add, Prod.snd_add]

lemma linearHouseAddEquivKlein4_def (P : LinearHouse) :
    linearHouseAddEquivKlein4 P =
      (MvPolynomial.eval ![1] P.1 + MvPolynomial.eval ![0] P.1, MvPolynomial.eval ![0] P.1) := rfl
@[simp, grind =] lemma linearHouseAddEquivKlein4_apply (P : LinearHouse) :
    linearHouseAddEquivKlein4 P =
      (MvPolynomial.eval ![1] P.1 + MvPolynomial.eval ![0] P.1, MvPolynomial.eval ![0] P.1) := rfl
@[simp, grind =] lemma linearHouseAddEquivKlein4_symm_apply_val (p : ZMod 2 × ZMod 2) :
    (linearHouseAddEquivKlein4.symm p).1 =
      MvPolynomial.C p.1 * MvPolynomial.X 0 + MvPolynomial.C p.2 := rfl

/-- Canonical `Fintype` instance on `LinearHouse`. -/
noncomputable instance instFintypeLinearHouse : Fintype LinearHouse :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) linearHouseAddEquivKlein4.symm.toEquiv

/-- The linear polynomial house `LinearHouse` has exact cardinality `4`. -/
theorem card_linearHouse : Fintype.card LinearHouse = 4 := by
  rw [Fintype.card_congr linearHouseAddEquivKlein4.toEquiv, Fintype.card_prod, ZMod.card]

/-- Intrinsic unary PBNF transform `(Bool → Bool) ≃ LinearHouse` parameterized by input polarity
`inputFlip : Bool` (`false` for normal input $p$, `true` for pullback input $p' = p + 1$) and
truth-reading `a₀ : ZMod 2` (`1` when `1 = True`, `0` when `0 = True`), constructed via
`BooleanFunction.anfPoly`. -/
noncomputable def unaryPBNFEquiv (inputFlip : Bool) (a₀ : ZMod 2) :
    (Bool → Bool) ≃ LinearHouse where
  toFun u :=
    ⟨BooleanFunction.anfPoly fun y : Fin 1 → ZMod 2 ↦
        BooleanFunction.boolEquivZMod2
          (u (BooleanFunction.boolEquivZMod2.symm (if inputFlip then y 0 + 1 else y 0))) +
          (1 + a₀),
      BooleanFunction.isMultilinearPoly_anfPoly _⟩
  invFun P b :=
    BooleanFunction.boolEquivZMod2.symm
      (MvPolynomial.eval
        ![if inputFlip then BooleanFunction.boolEquivZMod2 b + 1
          else BooleanFunction.boolEquivZMod2 b] P.1 + (1 + a₀))
  left_inv u := by
    ext b; dsimp only; rw [BooleanFunction.eval_anfPoly]
    simp only [Matrix.cons_val_zero, zmod2_flip_involutive, zmod2_add_cancel_right,
      Equiv.symm_apply_apply]
  right_inv P := by
    ext1
    refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
      (BooleanFunction.isMultilinearPoly_anfPoly _) P.2 fun y ↦ ?_
    rw [BooleanFunction.eval_anfPoly]
    simp only [Equiv.apply_symm_apply, zmod2_add_cancel_right]
    have hy : ![if inputFlip then (if inputFlip then y 0 + 1 else y 0) + 1
        else (if inputFlip then y 0 + 1 else y 0)] = y := by
      ext i; fin_cases i; exact zmod2_flip_involutive inputFlip (y 0)
    rw [hy]

lemma unaryPBNFEquiv_def (inputFlip : Bool) (a₀ : ZMod 2) (u : Bool → Bool) :
    (unaryPBNFEquiv inputFlip a₀ u).1 =
      BooleanFunction.anfPoly fun y : Fin 1 → ZMod 2 ↦
        BooleanFunction.boolEquivZMod2
          (u (BooleanFunction.boolEquivZMod2.symm (if inputFlip then y 0 + 1 else y 0))) +
          (1 + a₀) := rfl

/-- Evaluation law characterizing `unaryPBNFEquiv`: evaluating `(unaryPBNFEquiv inputFlip a₀ u).1`
at `![if inputFlip then x + 1 else x]` yields the shifted truth output of `u` at `x`. -/
theorem eval_unaryPBNFEquiv (inputFlip : Bool) (a₀ : ZMod 2) (u : Bool → Bool) (x : ZMod 2) :
    MvPolynomial.eval ![if inputFlip then x + 1 else x] (unaryPBNFEquiv inputFlip a₀ u).1 =
      BooleanFunction.boolEquivZMod2 (u (BooleanFunction.boolEquivZMod2.symm x)) + (1 + a₀) := by
  rw [unaryPBNFEquiv_def, BooleanFunction.eval_anfPoly]
  simp only [Matrix.cons_val_zero, zmod2_flip_involutive]

@[simp, grind =] lemma unaryPBNFEquiv_symm_apply (inputFlip : Bool) (a₀ : ZMod 2)
    (P : LinearHouse) (b : Bool) :
    (unaryPBNFEquiv inputFlip a₀).symm P b =
      BooleanFunction.boolEquivZMod2.symm
        (MvPolynomial.eval
          ![if inputFlip then BooleanFunction.boolEquivZMod2 b + 1
            else BooleanFunction.boolEquivZMod2 b] P.1 + (1 + a₀)) := rfl

/-- Flipping the truth-reading parameter `a₀ ↦ a₀ + 1` translates `unaryPBNFEquiv` by `+ 1` in
`LinearHouse`. -/
theorem unaryPBNFEquiv_add_one (inputFlip : Bool) (a₀ : ZMod 2) (u : Bool → Bool) :
    unaryPBNFEquiv inputFlip (a₀ + 1) u = unaryPBNFEquiv inputFlip a₀ u + 1 := by
  ext1
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (unaryPBNFEquiv inputFlip (a₀ + 1) u).2 (unaryPBNFEquiv inputFlip a₀ u + 1).2 fun y ↦ ?_
  have hy : y = ![if inputFlip then (if inputFlip then y 0 + 1 else y 0) + 1
      else (if inputFlip then y 0 + 1 else y 0)] := by
    ext i; fin_cases i; exact (zmod2_flip_involutive inputFlip (y 0)).symm
  rw [hy, LinearHouse.val_add, LinearHouse.val_one, map_add, map_one, eval_unaryPBNFEquiv,
    eval_unaryPBNFEquiv]
  ring

/-- Composing a unary operator with `uNot` translates `unaryPBNFEquiv` by `+ 1` in
`LinearHouse`. -/
theorem unaryPBNFEquiv_uNot_comp (inputFlip : Bool) (a₀ : ZMod 2) (u : Bool → Bool) :
    unaryPBNFEquiv inputFlip a₀ (fun b ↦ uNot (u b)) = unaryPBNFEquiv inputFlip a₀ u + 1 := by
  ext1
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (unaryPBNFEquiv inputFlip a₀ (fun b ↦ uNot (u b))).2
    (unaryPBNFEquiv inputFlip a₀ u + 1).2 fun y ↦ ?_
  have hy : y = ![if inputFlip then (if inputFlip then y 0 + 1 else y 0) + 1
      else (if inputFlip then y 0 + 1 else y 0)] := by
    ext i; fin_cases i; exact (zmod2_flip_involutive inputFlip (y 0)).symm
  rw [hy, LinearHouse.val_add, LinearHouse.val_one, map_add, map_one, eval_unaryPBNFEquiv,
    eval_unaryPBNFEquiv, uNot_apply, BooleanFunction.boolEquivZMod2_not]
  ring

/-- Substituting `X 0 ↦ X 0 + 1` via `MvPolynomial.aeval` flips `inputFlip` in
`unaryPBNFEquiv`. -/
theorem aeval_shift_unaryPBNFEquiv (inputFlip : Bool) (a₀ : ZMod 2) (u : Bool → Bool) :
    MvPolynomial.aeval (![MvPolynomial.X 0 + 1] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2))
        (unaryPBNFEquiv inputFlip a₀ u).1 =
      (unaryPBNFEquiv (!inputFlip) a₀ u).1 := by
  have hml : BooleanFunction.IsMultilinearPoly
      (MvPolynomial.aeval (![MvPolynomial.X 0 + 1] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2))
        (unaryPBNFEquiv inputFlip a₀ u).1) := by
    rcases (isMultilinearPoly_fin1_iff _).mp (unaryPBNFEquiv inputFlip a₀ u).2 with ⟨a₁, c₀, hP⟩
    rw [hP, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero]
    have hlin : (MvPolynomial.C a₁ * (MvPolynomial.X 0 + 1) +
        MvPolynomial.C c₀ : MvPolynomial (Fin 1) (ZMod 2)) = linPoly a₁ (a₁ + c₀) := by
      rw [linPoly, map_add]; ring
    change BooleanFunction.IsMultilinearPoly
      (MvPolynomial.C a₁ * (MvPolynomial.X 0 + 1) + MvPolynomial.C c₀)
    rw [hlin]
    exact isMultilinearPoly_linPoly a₁ (a₁ + c₀)
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq hml
    (unaryPBNFEquiv (!inputFlip) a₀ u).2 fun y ↦ ?_
  change MvPolynomial.eval y
      (MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0 + 1]
        (unaryPBNFEquiv inputFlip a₀ u).1) = _
  rw [MvPolynomial.eval_eval₂]
  have hevC : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id (ZMod 2) := by ext; simp
  rw [hevC, MvPolynomial.eval₂_id]
  have hsub : (fun i : Fin 1 ↦ MvPolynomial.eval y
      (![MvPolynomial.X (0 : Fin 1) + 1] i)) =
      ![if inputFlip then (if !inputFlip then y 0 + 1 else y 0) + 1
        else (if !inputFlip then y 0 + 1 else y 0)] := by
    ext i; fin_cases i; cases inputFlip <;> simp
  have hy : y = ![if !inputFlip then (if !inputFlip then y 0 + 1 else y 0) + 1
      else (if !inputFlip then y 0 + 1 else y 0)] := by
    ext i; fin_cases i; exact (zmod2_flip_involutive (!inputFlip) (y 0)).symm
  change MvPolynomial.eval (fun i : Fin 1 ↦ MvPolynomial.eval y (![MvPolynomial.X 0 + 1] i)) _ = _
  rw [hsub, eval_unaryPBNFEquiv]
  conv_rhs => rw [hy, eval_unaryPBNFEquiv]

/-- Little normal family $f(p, 1)$ (`inputFlip = false`, `a₀ = 1`). -/
noncomputable def littleNormalFamily (u : Bool → Bool) : MvPolynomial (Fin 1) (ZMod 2) :=
  (unaryPBNFEquiv false 1 u).1
lemma littleNormalFamily_def (u : Bool → Bool) :
    littleNormalFamily u = (unaryPBNFEquiv false 1 u).1 := rfl

/-- Little complement family $f(p, 0)$ (`inputFlip = false`, `a₀ = 0`). -/
noncomputable def littleComplementFamily (u : Bool → Bool) : MvPolynomial (Fin 1) (ZMod 2) :=
  (unaryPBNFEquiv false 0 u).1
lemma littleComplementFamily_def (u : Bool → Bool) :
    littleComplementFamily u = (unaryPBNFEquiv false 0 u).1 := rfl

/-- Little pullback family $f(p', 1)$ (`inputFlip = true`, `a₀ = 1`). -/
noncomputable def littlePullbackFamily (u : Bool → Bool) : MvPolynomial (Fin 1) (ZMod 2) :=
  (unaryPBNFEquiv true 1 u).1
lemma littlePullbackFamily_def (u : Bool → Bool) :
    littlePullbackFamily u = (unaryPBNFEquiv true 1 u).1 := rfl

/-- Little pullback complement family $f(p', 0)$ (`inputFlip = true`, `a₀ = 0`). -/
noncomputable def littlePullbackComplFamily (u : Bool → Bool) : MvPolynomial (Fin 1) (ZMod 2) :=
  (unaryPBNFEquiv true 0 u).1
lemma littlePullbackComplFamily_def (u : Bool → Bool) :
    littlePullbackComplFamily u = (unaryPBNFEquiv true 0 u).1 := rfl

/-- Klein-4 output-complement action relating `littleComplementFamily` to `littleNormalFamily`. -/
theorem littleComplementFamily_eq_add_one (u : Bool → Bool) :
    littleComplementFamily u = littleNormalFamily u + 1 := by
  have h := congrArg Subtype.val (unaryPBNFEquiv_add_one false 1 u)
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at h; exact h

/-- Klein-4 input-pullback action relating `littlePullbackFamily` to `littleNormalFamily`. -/
theorem littlePullbackFamily_eq_aeval (u : Bool → Bool) :
    littlePullbackFamily u =
      MvPolynomial.aeval (![MvPolynomial.X 0 + 1] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2))
        (littleNormalFamily u) :=
  (aeval_shift_unaryPBNFEquiv false 1 u).symm

/-- Klein-4 output-complement action relating `littlePullbackComplFamily` to
`littlePullbackFamily`. -/
theorem littlePullbackComplFamily_eq_add_one (u : Bool → Bool) :
    littlePullbackComplFamily u = littlePullbackFamily u + 1 := by
  have h := congrArg Subtype.val (unaryPBNFEquiv_add_one true 1 u)
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at h; exact h

/-- Full Klein-4 diagonal action relating `littlePullbackComplFamily` to `littleNormalFamily`. -/
theorem littlePullbackComplFamily_eq_aeval_add_one (u : Bool → Bool) :
    littlePullbackComplFamily u =
      MvPolynomial.aeval (![MvPolynomial.X 0 + 1] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2))
        (littleNormalFamily u) + 1 := by
  rw [littlePullbackComplFamily_eq_add_one, littlePullbackFamily_eq_aeval]

/-- `BooleanFunction.polyInputPullback` (`X 0 ↦ X 0 + 1`) maps `littleNormalFamily` to
`littlePullbackFamily`. -/
theorem littlePullbackFamily_eq_polyInputPullback (u : Bool → Bool) :
    littlePullbackFamily u = BooleanFunction.polyInputPullback (littleNormalFamily u) := by
  have hf : (![MvPolynomial.X 0 + 1] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) =
      fun i ↦ MvPolynomial.X i + 1 := by
    ext i; fin_cases i; rfl
  rw [littlePullbackFamily_eq_aeval, hf, BooleanFunction.polyInputPullback_def]

/-- Church / De Morgan polynomial duality on `LinearHouse`: `littlePullbackComplFamily u` equals
`BooleanFunction.polyInputPullback (littleNormalFamily u) + 1`. -/
theorem littlePullbackComplFamily_eq_polyInputPullback_add_one (u : Bool → Bool) :
    littlePullbackComplFamily u =
      BooleanFunction.polyInputPullback (littleNormalFamily u) + 1 := by
  rw [littlePullbackComplFamily_eq_add_one, littlePullbackFamily_eq_polyInputPullback]

private lemma unaryPBNF_val_eq {inputFlip : Bool} {a₀ a₁ c₀ : ZMod 2} {u : Bool → Bool}
    {Q : MvPolynomial (Fin 1) (ZMod 2)} (hQ : Q = linPoly a₁ c₀)
    (hval : ∀ x : ZMod 2,
      a₁ * (if inputFlip then x + 1 else x) + c₀ =
        BooleanFunction.boolEquivZMod2 (u (BooleanFunction.boolEquivZMod2.symm x)) + (1 + a₀)) :
    (unaryPBNFEquiv inputFlip a₀ u).1 = Q := by
  subst hQ
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (unaryPBNFEquiv inputFlip a₀ u).2 (isMultilinearPoly_linPoly a₁ c₀) fun y ↦ ?_
  have hy : y = ![if inputFlip then (if inputFlip then y 0 + 1 else y 0) + 1
      else (if inputFlip then y 0 + 1 else y 0)] := by
    ext i; fin_cases i; exact (zmod2_flip_involutive inputFlip (y 0)).symm
  conv_lhs => rw [hy, eval_unaryPBNFEquiv]
  rw [eval_linPoly]
  have hspec := hval (if inputFlip then y 0 + 1 else y 0)
  rw [zmod2_flip_involutive] at hspec; exact hspec.symm

private lemma lin_00 : (0 : MvPolynomial (Fin 1) (ZMod 2)) = linPoly 0 0 := by simp [linPoly]
private lemma lin_01 : (1 : MvPolynomial (Fin 1) (ZMod 2)) = linPoly 0 1 := by simp [linPoly]
private lemma lin_10 : (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) = linPoly 1 0 := by
  simp [linPoly]
private lemma lin_11 : (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) (ZMod 2)) = linPoly 1 1 := by
  simp [linPoly]

/-- Little normal family value on `uId`: `X 0`. -/
@[simp, grind =] theorem littleNormalFamily_uId : littleNormalFamily uId = MvPolynomial.X 0 :=
  unaryPBNF_val_eq lin_10 (by decide)
/-- Little normal family value on `uZero`: `0`. -/
@[simp, grind =] theorem littleNormalFamily_uZero : littleNormalFamily uZero = 0 :=
  unaryPBNF_val_eq lin_00 (by decide)
/-- Little normal family value on `uNot`: `X 0 + 1`. -/
@[simp, grind =] theorem littleNormalFamily_uNot :
    littleNormalFamily uNot = MvPolynomial.X 0 + 1 := unaryPBNF_val_eq lin_11 (by decide)
/-- Little normal family value on `uOne`: `1`. -/
@[simp, grind =] theorem littleNormalFamily_uOne : littleNormalFamily uOne = 1 :=
  unaryPBNF_val_eq lin_01 (by decide)

/-- Little complement family value on `uId`: `X 0 + 1`. -/
@[simp, grind =] theorem littleComplementFamily_uId :
    littleComplementFamily uId = MvPolynomial.X 0 + 1 := unaryPBNF_val_eq lin_11 (by decide)
/-- Little complement family value on `uZero`: `1`. -/
@[simp, grind =] theorem littleComplementFamily_uZero : littleComplementFamily uZero = 1 :=
  unaryPBNF_val_eq lin_01 (by decide)
/-- Little complement family value on `uNot`: `X 0`. -/
@[simp, grind =] theorem littleComplementFamily_uNot :
    littleComplementFamily uNot = MvPolynomial.X 0 := unaryPBNF_val_eq lin_10 (by decide)
/-- Little complement family value on `uOne`: `0`. -/
@[simp, grind =] theorem littleComplementFamily_uOne : littleComplementFamily uOne = 0 :=
  unaryPBNF_val_eq lin_00 (by decide)

/-- Little pullback family value on `uId`: `X 0 + 1`. -/
@[simp, grind =] theorem littlePullbackFamily_uId :
    littlePullbackFamily uId = MvPolynomial.X 0 + 1 := unaryPBNF_val_eq lin_11 (by decide)
/-- Little pullback family value on `uZero`: `0`. -/
@[simp, grind =] theorem littlePullbackFamily_uZero : littlePullbackFamily uZero = 0 :=
  unaryPBNF_val_eq lin_00 (by decide)
/-- Little pullback family value on `uNot`: `X 0`. -/
@[simp, grind =] theorem littlePullbackFamily_uNot :
    littlePullbackFamily uNot = MvPolynomial.X 0 := unaryPBNF_val_eq lin_10 (by decide)
/-- Little pullback family value on `uOne`: `1`. -/
@[simp, grind =] theorem littlePullbackFamily_uOne : littlePullbackFamily uOne = 1 :=
  unaryPBNF_val_eq lin_01 (by decide)

/-- Little pullback complement family value on `uId`: `X 0`. -/
@[simp, grind =] theorem littlePullbackComplFamily_uId :
    littlePullbackComplFamily uId = MvPolynomial.X 0 := unaryPBNF_val_eq lin_10 (by decide)
/-- Little pullback complement family value on `uZero`: `1`. -/
@[simp, grind =] theorem littlePullbackComplFamily_uZero : littlePullbackComplFamily uZero = 1 :=
  unaryPBNF_val_eq lin_01 (by decide)
/-- Little pullback complement family value on `uNot`: `X 0 + 1`. -/
@[simp, grind =] theorem littlePullbackComplFamily_uNot :
    littlePullbackComplFamily uNot = MvPolynomial.X 0 + 1 := unaryPBNF_val_eq lin_11 (by decide)
/-- Little pullback complement family value on `uOne`: `0`. -/
@[simp, grind =] theorem littlePullbackComplFamily_uOne : littlePullbackComplFamily uOne = 0 :=
  unaryPBNF_val_eq lin_00 (by decide)

end LinearHouse

/-! ### Part 2: Quadratic House `H` (`j = 2`) and 4 DBNF Minterm Particles -/

section QuadraticHouse

/-- The quadratic polynomial house $\mathcal{H}$ of multilinear polynomials in two variables over
$\mathbb{Z}_2$, consisting of all 16 polynomials `a₁ p q + a₂ p + a₃ q + a₄`. -/
def QuadraticHouse : Type :=
  { P : MvPolynomial (Fin 2) (ZMod 2) // BooleanFunction.IsMultilinearPoly P }
lemma quadraticHouse_def :
    QuadraticHouse = { P : MvPolynomial (Fin 2) (ZMod 2) // BooleanFunction.IsMultilinearPoly P } :=
  rfl

/-- Extensionality for `QuadraticHouse`. -/
@[ext] theorem QuadraticHouse.ext {P Q : QuadraticHouse} (h : P.1 = Q.1) : P = Q := Subtype.ext h

/-- ANF-reduced pointwise multiplication on `QuadraticHouse`. -/
noncomputable def QuadraticHouse.mul (P Q : QuadraticHouse) : QuadraticHouse :=
  ⟨BooleanFunction.anfPoly (fun x ↦ MvPolynomial.eval x P.1 * MvPolynomial.eval x Q.1),
    BooleanFunction.isMultilinearPoly_anfPoly _⟩

private lemma qh_eval_mul (P Q : QuadraticHouse) (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x (QuadraticHouse.mul P Q).1 =
      MvPolynomial.eval x P.1 * MvPolynomial.eval x Q.1 := by
  rw [QuadraticHouse.mul, BooleanFunction.eval_anfPoly]

private lemma qh_mul_eq {P Q R : MvPolynomial (Fin 2) (ZMod 2)}
    (hR : BooleanFunction.IsMultilinearPoly R)
    (heval : ∀ x : Fin 2 → ZMod 2,
      MvPolynomial.eval x P * MvPolynomial.eval x Q = MvPolynomial.eval x R) :
    BooleanFunction.anfPoly (fun x ↦ MvPolynomial.eval x P * MvPolynomial.eval x Q) = R :=
  BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (BooleanFunction.isMultilinearPoly_anfPoly _) hR fun x ↦ by
      rw [BooleanFunction.eval_anfPoly, heval]

private lemma qh_mul_assoc (a b c : QuadraticHouse) :
    QuadraticHouse.mul (QuadraticHouse.mul a b) c =
      QuadraticHouse.mul a (QuadraticHouse.mul b c) :=
  QuadraticHouse.ext <| BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (QuadraticHouse.mul (QuadraticHouse.mul a b) c).2
    (QuadraticHouse.mul a (QuadraticHouse.mul b c)).2 fun x ↦ by
      simp only [qh_eval_mul, mul_assoc]

private lemma qh_one_mul (a : QuadraticHouse) :
    QuadraticHouse.mul ⟨1, isMultilinearPoly_one⟩ a = a :=
  QuadraticHouse.ext <| qh_mul_eq a.2 fun _ ↦ by rw [map_one, one_mul]

private lemma qh_mul_one (a : QuadraticHouse) :
    QuadraticHouse.mul a ⟨1, isMultilinearPoly_one⟩ = a :=
  QuadraticHouse.ext <| qh_mul_eq a.2 fun _ ↦ by rw [map_one, mul_one]

private lemma qh_zero_mul (a : QuadraticHouse) :
    QuadraticHouse.mul ⟨0, isMultilinearPoly_zero⟩ a = ⟨0, isMultilinearPoly_zero⟩ :=
  QuadraticHouse.ext <| qh_mul_eq isMultilinearPoly_zero fun _ ↦ by rw [map_zero, zero_mul]

private lemma qh_mul_zero (a : QuadraticHouse) :
    QuadraticHouse.mul a ⟨0, isMultilinearPoly_zero⟩ = ⟨0, isMultilinearPoly_zero⟩ :=
  QuadraticHouse.ext <| qh_mul_eq isMultilinearPoly_zero fun _ ↦ by rw [map_zero, mul_zero]

private lemma qh_left_distrib (a b c : QuadraticHouse) :
    QuadraticHouse.mul a ⟨b.1 + c.1, isMultilinearPoly_add b.2 c.2⟩ =
      ⟨(QuadraticHouse.mul a b).1 + (QuadraticHouse.mul a c).1,
        isMultilinearPoly_add (QuadraticHouse.mul a b).2 (QuadraticHouse.mul a c).2⟩ :=
  QuadraticHouse.ext <| BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (QuadraticHouse.mul a ⟨b.1 + c.1, isMultilinearPoly_add b.2 c.2⟩).2
    (isMultilinearPoly_add (QuadraticHouse.mul a b).2 (QuadraticHouse.mul a c).2) fun x ↦ by
      dsimp only [QuadraticHouse.mul]
      rw [BooleanFunction.eval_anfPoly, map_add, map_add, BooleanFunction.eval_anfPoly,
        BooleanFunction.eval_anfPoly, mul_add]

private lemma qh_right_distrib (a b c : QuadraticHouse) :
    QuadraticHouse.mul ⟨a.1 + b.1, isMultilinearPoly_add a.2 b.2⟩ c =
      ⟨(QuadraticHouse.mul a c).1 + (QuadraticHouse.mul b c).1,
        isMultilinearPoly_add (QuadraticHouse.mul a c).2 (QuadraticHouse.mul b c).2⟩ :=
  QuadraticHouse.ext <| BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (QuadraticHouse.mul ⟨a.1 + b.1, isMultilinearPoly_add a.2 b.2⟩ c).2
    (isMultilinearPoly_add (QuadraticHouse.mul a c).2 (QuadraticHouse.mul b c).2) fun x ↦ by
      dsimp only [QuadraticHouse.mul]
      rw [BooleanFunction.eval_anfPoly, map_add, map_add, BooleanFunction.eval_anfPoly,
        BooleanFunction.eval_anfPoly, add_mul]

private lemma qh_mul_self (a : QuadraticHouse) : QuadraticHouse.mul a a = a :=
  QuadraticHouse.ext <| qh_mul_eq a.2 fun _ ↦ BooleanRing.mul_self _

/-- Canonical Boolean ring structure on `QuadraticHouse` (Section 4, Definition 4.7), with
pointwise polynomial addition and ANF-reduced multiplication. -/
noncomputable instance instBooleanRingQuadraticHouse : BooleanRing QuadraticHouse where
  zero := ⟨0, isMultilinearPoly_zero⟩
  one := ⟨1, isMultilinearPoly_one⟩
  add P Q := ⟨P.1 + Q.1, isMultilinearPoly_add P.2 Q.2⟩
  neg P := ⟨-P.1, isMultilinearPoly_neg P.2⟩
  sub P Q := ⟨P.1 - Q.1, isMultilinearPoly_sub P.2 Q.2⟩
  nsmul n P := ⟨n • P.1, isMultilinearPoly_nsmul n P.2⟩
  zsmul z P := ⟨z • P.1, isMultilinearPoly_zsmul z P.2⟩
  mul := QuadraticHouse.mul
  add_assoc a b c := QuadraticHouse.ext (add_assoc a.1 b.1 c.1)
  zero_add a := QuadraticHouse.ext (zero_add a.1)
  add_zero a := QuadraticHouse.ext (add_zero a.1)
  nsmul_zero x := QuadraticHouse.ext (zero_smul ℕ x.1)
  nsmul_succ n x := QuadraticHouse.ext (succ_nsmul x.1 n)
  add_comm a b := QuadraticHouse.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := QuadraticHouse.ext (sub_eq_add_neg a.1 b.1)
  zsmul_zero' a := QuadraticHouse.ext (zero_smul ℤ a.1)
  zsmul_succ' n a := QuadraticHouse.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := QuadraticHouse.ext (SubNegMonoid.zsmul_neg' n a.1)
  neg_add_cancel a := QuadraticHouse.ext (neg_add_cancel a.1)
  mul_assoc a b c := by exact qh_mul_assoc a b c
  one_mul a := by exact qh_one_mul a
  mul_one a := by exact qh_mul_one a
  zero_mul a := by exact qh_zero_mul a
  mul_zero a := by exact qh_mul_zero a
  left_distrib a b c := by exact qh_left_distrib a b c
  right_distrib a b c := by exact qh_right_distrib a b c
  isIdempotentElem a := by exact qh_mul_self a

@[simp, grind =] lemma QuadraticHouse.val_zero : (0 : QuadraticHouse).1 = 0 := rfl
@[simp, grind =] lemma QuadraticHouse.val_one : (1 : QuadraticHouse).1 = 1 := rfl
@[simp, grind =] lemma QuadraticHouse.val_add (P Q : QuadraticHouse) : (P + Q).1 = P.1 + Q.1 := rfl
@[simp, grind =] lemma QuadraticHouse.val_neg (P : QuadraticHouse) : (-P).1 = -P.1 := rfl
@[simp, grind =] lemma QuadraticHouse.val_sub (P Q : QuadraticHouse) : (P - Q).1 = P.1 - Q.1 := rfl
@[simp, grind =] lemma QuadraticHouse.val_mul (P Q : QuadraticHouse) :
    (P * Q).1 =
      BooleanFunction.anfPoly (fun x ↦ MvPolynomial.eval x P.1 * MvPolynomial.eval x Q.1) := rfl

/-- Classical decidable equality on `QuadraticHouse`. -/
noncomputable instance instDecidableEqQuadraticHouse : DecidableEq QuadraticHouse :=
  Classical.decEq QuadraticHouse

/-- Multilinear quadratic polynomial `a₁ * X 0 * X 1 + a₂ * X 0 + a₃ * X 1 + a₄` in
`MvPolynomial (Fin 2) (ZMod 2)`. -/
noncomputable def quadPoly (a₁ a₂ a₃ a₄ : ZMod 2) : MvPolynomial (Fin 2) (ZMod 2) :=
  MvPolynomial.C a₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C a₂ * MvPolynomial.X 0 +
    MvPolynomial.C a₃ * MvPolynomial.X 1 +
    MvPolynomial.C a₄

lemma quadPoly_def (a₁ a₂ a₃ a₄ : ZMod 2) :
    quadPoly a₁ a₂ a₃ a₄ =
      MvPolynomial.C a₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C a₂ * MvPolynomial.X 0 +
        MvPolynomial.C a₃ * MvPolynomial.X 1 +
        MvPolynomial.C a₄ := rfl

/-- Every quadratic polynomial `quadPoly a₁ a₂ a₃ a₄` over `ZMod 2` is multilinear. -/
lemma isMultilinearPoly_quadPoly (a₁ a₂ a₃ a₄ : ZMod 2) :
    BooleanFunction.IsMultilinearPoly (quadPoly a₁ a₂ a₃ a₄) := by
  rw [quadPoly, mul_assoc (MvPolynomial.C a₁)]
  exact isMultilinearPoly_add
    (isMultilinearPoly_add
      (isMultilinearPoly_add (isMultilinearPoly_C_mul a₁ isMultilinearPoly_X0_mul_X1)
        (isMultilinearPoly_C_mul a₂ (isMultilinearPoly_X 0)))
      (isMultilinearPoly_C_mul a₃ (isMultilinearPoly_X 1)))
    (isMultilinearPoly_C a₄)

private lemma eval_quadPoly (a₁ a₂ a₃ a₄ : ZMod 2) (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x (quadPoly a₁ a₂ a₃ a₄) = a₁ * x 0 * x 1 + a₂ * x 0 + a₃ * x 1 + a₄ := by
  simp [quadPoly]

private lemma quadPoly_mobius_eval (P : MvPolynomial (Fin 2) (ZMod 2)) (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x
      (quadPoly
        (MvPolynomial.eval ![1, 1] P + MvPolynomial.eval ![1, 0] P +
          MvPolynomial.eval ![0, 1] P + MvPolynomial.eval ![0, 0] P)
        (MvPolynomial.eval ![1, 0] P + MvPolynomial.eval ![0, 0] P)
        (MvPolynomial.eval ![0, 1] P + MvPolynomial.eval ![0, 0] P)
        (MvPolynomial.eval ![0, 0] P)) =
      MvPolynomial.eval x P := by
  rw [eval_quadPoly]
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  conv_rhs => rw [hx]
  rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;> rw [h0, h1]
  · simp
  · simp [zmod2_add_cancel_right]
  · simp [zmod2_add_cancel_right]
  · simp only [mul_one]
    calc (MvPolynomial.eval ![1, 1] P + MvPolynomial.eval ![1, 0] P +
            MvPolynomial.eval ![0, 1] P + MvPolynomial.eval ![0, 0] P) +
          (MvPolynomial.eval ![1, 0] P + MvPolynomial.eval ![0, 0] P) +
          (MvPolynomial.eval ![0, 1] P + MvPolynomial.eval ![0, 0] P) +
          MvPolynomial.eval ![0, 0] P
        = MvPolynomial.eval ![1, 1] P +
            2 * (MvPolynomial.eval ![1, 0] P + MvPolynomial.eval ![0, 1] P +
              2 * MvPolynomial.eval ![0, 0] P) := by ring
      _ = MvPolynomial.eval ![1, 1] P := by simp [show (2 : ZMod 2) = 0 by decide]

/-- A polynomial in `MvPolynomial (Fin 2) (ZMod 2)` is multilinear if and only if it has the form
`C a₁ * X 0 * X 1 + C a₂ * X 0 + C a₃ * X 1 + C a₄` for `a₁, a₂, a₃, a₄ : ZMod 2`. -/
theorem isMultilinearPoly_fin2_iff (P : MvPolynomial (Fin 2) (ZMod 2)) :
    BooleanFunction.IsMultilinearPoly P ↔
      ∃ a₁ a₂ a₃ a₄ : ZMod 2,
        P = MvPolynomial.C a₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C a₂ * MvPolynomial.X 0 +
          MvPolynomial.C a₃ * MvPolynomial.X 1 +
          MvPolynomial.C a₄ := by
  refine ⟨fun hP ↦ ?_, fun ⟨a₁, a₂, a₃, a₄, hEq⟩ ↦ hEq ▸ isMultilinearPoly_quadPoly a₁ a₂ a₃ a₄⟩
  refine ⟨MvPolynomial.eval ![1, 1] P + MvPolynomial.eval ![1, 0] P +
      MvPolynomial.eval ![0, 1] P + MvPolynomial.eval ![0, 0] P,
    MvPolynomial.eval ![1, 0] P + MvPolynomial.eval ![0, 0] P,
    MvPolynomial.eval ![0, 1] P + MvPolynomial.eval ![0, 0] P,
    MvPolynomial.eval ![0, 0] P, ?_⟩
  exact BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq hP
    (isMultilinearPoly_quadPoly _ _ _ _) fun x ↦ (quadPoly_mobius_eval P x).symm

/-- Uniqueness of the four coefficients `(a₁, a₂, a₃, a₄)` in the multilinear expansion
`C a₁ * X 0 * X 1 + C a₂ * X 0 + C a₃ * X 1 + C a₄` over `ZMod 2`. -/
theorem quadraticPoly_coeff_unique {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ZMod 2}
    (h : (MvPolynomial.C a₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C a₂ * MvPolynomial.X 0 +
        MvPolynomial.C a₃ * MvPolynomial.X 1 +
        MvPolynomial.C a₄ : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.C b₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C b₂ * MvPolynomial.X 0 +
        MvPolynomial.C b₃ * MvPolynomial.X 1 +
        MvPolynomial.C b₄) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  have hev : ∀ x : Fin 2 → ZMod 2,
      a₁ * x 0 * x 1 + a₂ * x 0 + a₃ * x 1 + a₄ =
        b₁ * x 0 * x 1 + b₂ * x 0 + b₃ * x 1 + b₄ := fun x ↦ by
    simpa [quadPoly] using congrArg (MvPolynomial.eval x) h
  have h00 := hev ![0, 0]; have h10 := hev ![1, 0]
  have h01 := hev ![0, 1]; have h11 := hev ![1, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero,
    zero_add] at h00 h10 h01 h11
  subst h00
  have ha₂ : a₂ = b₂ := by
    calc a₂ = (a₂ + a₄) + a₄ := (zmod2_add_cancel_right a₂ a₄).symm
      _ = (b₂ + a₄) + a₄ := by rw [h10]
      _ = b₂ := zmod2_add_cancel_right b₂ a₄
  subst ha₂
  have ha₃ : a₃ = b₃ := by
    calc a₃ = (a₃ + a₄) + a₄ := (zmod2_add_cancel_right a₃ a₄).symm
      _ = (b₃ + a₄) + a₄ := by rw [h01]
      _ = b₃ := zmod2_add_cancel_right b₃ a₄
  subst ha₃
  refine ⟨?_, rfl, rfl, rfl⟩
  calc a₁ = ((a₁ + a₂ + a₃ + a₄) + a₄ + a₃) + a₂ := by simp [zmod2_add_cancel_right]
    _ = ((b₁ + a₂ + a₃ + a₄) + a₄ + a₃) + a₂ := by rw [h11]
    _ = b₁ := by simp [zmod2_add_cancel_right]

/-- Every element of `QuadraticHouse` has order at most `2` under addition: `P + P = 0`. -/
@[simp, grind =]
theorem quadraticHouse_add_self (P : QuadraticHouse) : P + P = 0 :=
  QuadraticHouse.ext (mvPoly_add_self P.1)

/-- Additive group isomorphism `QuadraticHouse ≃+ (Fin 4 → ZMod 2)` identifying each multilinear
quadratic polynomial `C a₁ * X 0 * X 1 + C a₂ * X 0 + C a₃ * X 1 + C a₄` with its 4-tuple of
coefficients `![a₁, a₂, a₃, a₄]`. -/
noncomputable def quadraticHouseAddEquivFin4 : QuadraticHouse ≃+ (Fin 4 → ZMod 2) where
  toFun P :=
    ![MvPolynomial.eval ![1, 1] P.1 + MvPolynomial.eval ![1, 0] P.1 +
        MvPolynomial.eval ![0, 1] P.1 + MvPolynomial.eval ![0, 0] P.1,
      MvPolynomial.eval ![1, 0] P.1 + MvPolynomial.eval ![0, 0] P.1,
      MvPolynomial.eval ![0, 1] P.1 + MvPolynomial.eval ![0, 0] P.1,
      MvPolynomial.eval ![0, 0] P.1]
  invFun a := ⟨quadPoly (a 0) (a 1) (a 2) (a 3), isMultilinearPoly_quadPoly (a 0) (a 1) (a 2) (a 3)⟩
  left_inv P := by
    ext1
    exact BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
      (isMultilinearPoly_quadPoly _ _ _ _) P.2 (quadPoly_mobius_eval P.1)
  right_inv a := by
    ext k
    fin_cases k
    · change (MvPolynomial.eval ![1, 1] (quadPoly _ _ _ _) +
          MvPolynomial.eval ![1, 0] (quadPoly _ _ _ _) +
          MvPolynomial.eval ![0, 1] (quadPoly _ _ _ _) +
          MvPolynomial.eval ![0, 0] (quadPoly _ _ _ _)) = a 0
      simp only [eval_quadPoly, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
        add_zero, zero_add]
      calc a 0 + a 1 + a 2 + a 3 + (a 1 + a 3) + (a 2 + a 3) + a 3
          = a 0 + 2 * (a 1 + a 2 + 2 * a 3) := by ring
        _ = a 0 := by simp [show (2 : ZMod 2) = 0 by decide]
    · simp [eval_quadPoly, zmod2_add_cancel_right]
    · simp [eval_quadPoly, zmod2_add_cancel_right]
    · simp [eval_quadPoly]
  map_add' P Q := by
    ext k
    fin_cases k <;> simp [QuadraticHouse.val_add] <;> ring

lemma quadraticHouseAddEquivFin4_def (P : QuadraticHouse) :
    quadraticHouseAddEquivFin4 P =
      ![MvPolynomial.eval ![1, 1] P.1 + MvPolynomial.eval ![1, 0] P.1 +
          MvPolynomial.eval ![0, 1] P.1 + MvPolynomial.eval ![0, 0] P.1,
        MvPolynomial.eval ![1, 0] P.1 + MvPolynomial.eval ![0, 0] P.1,
        MvPolynomial.eval ![0, 1] P.1 + MvPolynomial.eval ![0, 0] P.1,
        MvPolynomial.eval ![0, 0] P.1] := rfl

@[simp, grind =]
lemma quadraticHouseAddEquivFin4_symm_apply_val (a : Fin 4 → ZMod 2) :
    (quadraticHouseAddEquivFin4.symm a).1 =
      MvPolynomial.C (a 0) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (a 1) * MvPolynomial.X 0 +
        MvPolynomial.C (a 2) * MvPolynomial.X 1 +
        MvPolynomial.C (a 3) := rfl

/-- Canonical `Fintype` instance on `QuadraticHouse`. -/
noncomputable instance instFintypeQuadraticHouse : Fintype QuadraticHouse :=
  Fintype.ofEquiv (Fin 4 → ZMod 2) quadraticHouseAddEquivFin4.symm.toEquiv

/-- The quadratic polynomial house `QuadraticHouse` has exact cardinality `16`. -/
theorem card_quadraticHouse : Fintype.card QuadraticHouse = 16 := by
  rw [Fintype.card_congr quadraticHouseAddEquivFin4.toEquiv, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]
  norm_num

/-- Canonical Boolean ring isomorphism identifying `QuadraticHouse` with the Booleanization
quotient `CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))` via
`BooleanFunction.booleanizationMvPolynomialEquiv`. -/
noncomputable def quadraticHouseRingEquivBooleanization :
    QuadraticHouse ≃+* CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2)) where
  toFun P := CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) P.1
  invFun b :=
    ⟨BooleanFunction.anfPoly (BooleanFunction.booleanizationMvPolynomialEquiv b),
      BooleanFunction.isMultilinearPoly_anfPoly _⟩
  left_inv P := by
    ext1
    exact BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
      (BooleanFunction.isMultilinearPoly_anfPoly _) P.2 fun x ↦ by
        simp only [BooleanFunction.eval_anfPoly,
          BooleanFunction.booleanizationMvPolynomialEquiv_apply_mk]
  right_inv b := by
    dsimp only
    rw [← BooleanFunction.booleanizationMvPolynomialEquiv_symm_apply]
    exact BooleanFunction.booleanizationMvPolynomialEquiv.symm_apply_apply b
  map_mul' P Q := by
    apply BooleanFunction.booleanizationMvPolynomialEquiv.injective
    ext x
    simp only [BooleanFunction.booleanizationMvPolynomialEquiv_apply_mk, QuadraticHouse.val_mul,
      BooleanFunction.eval_anfPoly, map_mul, Pi.mul_apply]
  map_add' P Q := by
    rw [QuadraticHouse.val_add, map_add]

lemma quadraticHouseRingEquivBooleanization_def (P : QuadraticHouse) :
    quadraticHouseRingEquivBooleanization P =
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) P.1 := rfl
@[simp, grind =] lemma quadraticHouseRingEquivBooleanization_apply (P : QuadraticHouse) :
    quadraticHouseRingEquivBooleanization P =
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) P.1 := rfl
@[simp, grind =] lemma quadraticHouseRingEquivBooleanization_symm_apply_val
    (b : CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))) :
    (quadraticHouseRingEquivBooleanization.symm b).1 =
      BooleanFunction.anfPoly (BooleanFunction.booleanizationMvPolynomialEquiv b) := rfl

/-- Canonical equivalence identifying `QuadraticHouse` with the Booleanization quotient
`CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))` via
`BooleanFunction.booleanizationMvPolynomialEquiv`. -/
noncomputable def quadraticHouseEquivBooleanization :
    QuadraticHouse ≃ CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2)) :=
  quadraticHouseRingEquivBooleanization.toEquiv

lemma quadraticHouseEquivBooleanization_def (P : QuadraticHouse) :
    quadraticHouseEquivBooleanization P =
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) P.1 := rfl
@[simp, grind =] lemma quadraticHouseEquivBooleanization_apply (P : QuadraticHouse) :
    quadraticHouseEquivBooleanization P =
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2)) P.1 := rfl
@[simp, grind =] lemma quadraticHouseEquivBooleanization_symm_apply_val
    (b : CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))) :
    (quadraticHouseEquivBooleanization.symm b).1 =
      BooleanFunction.anfPoly (BooleanFunction.booleanizationMvPolynomialEquiv b) := rfl

/-- First DBNF minterm particle $pq$ (`X 0 * X 1`), corresponding to $x \land y$. -/
noncomputable def particlePQ : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
lemma particlePQ_def : particlePQ = MvPolynomial.X 0 * MvPolynomial.X 1 := rfl

/-- Second DBNF minterm particle $p(q + 1)$ (`X 0 * (X 1 + 1)`), corresponding to
$x \land \lnot y$. -/
noncomputable def particlePNotQ : MvPolynomial (Fin 2) (ZMod 2) :=
  MvPolynomial.X 0 * (MvPolynomial.X 1 + 1)
lemma particlePNotQ_def : particlePNotQ = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) := rfl

/-- Third DBNF minterm particle $(p + 1)q$ (`(X 0 + 1) * X 1`), corresponding to
$\lnot x \land y$. -/
noncomputable def particleNotPQ : MvPolynomial (Fin 2) (ZMod 2) :=
  (MvPolynomial.X 0 + 1) * MvPolynomial.X 1
lemma particleNotPQ_def : particleNotPQ = (MvPolynomial.X 0 + 1) * MvPolynomial.X 1 := rfl

/-- Fourth DBNF minterm particle $(p + 1)(q + 1)$ (`(X 0 + 1) * (X 1 + 1)`), corresponding to
$\lnot x \land \lnot y$. -/
noncomputable def particleNotPNotQ : MvPolynomial (Fin 2) (ZMod 2) :=
  (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)
lemma particleNotPNotQ_def :
    particleNotPNotQ = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) := rfl

/-- `particlePQ` equals `BooleanFunction.mintermPoly ![true, true]`. -/
theorem particlePQ_eq_mintermPoly : particlePQ = BooleanFunction.mintermPoly ![true, true] := by
  rw [particlePQ_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_two]; simp
/-- `particlePNotQ` equals `BooleanFunction.mintermPoly ![true, false]`. -/
theorem particlePNotQ_eq_mintermPoly :
    particlePNotQ = BooleanFunction.mintermPoly ![true, false] := by
  rw [particlePNotQ_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_two]; simp
/-- `particleNotPQ` equals `BooleanFunction.mintermPoly ![false, true]`. -/
theorem particleNotPQ_eq_mintermPoly :
    particleNotPQ = BooleanFunction.mintermPoly ![false, true] := by
  rw [particleNotPQ_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_two]; simp
/-- `particleNotPNotQ` equals `BooleanFunction.mintermPoly ![false, false]`. -/
theorem particleNotPNotQ_eq_mintermPoly :
    particleNotPNotQ = BooleanFunction.mintermPoly ![false, false] := by
  rw [particleNotPNotQ_def, BooleanFunction.mintermPoly_def, Fin.prod_univ_two]; simp

/-- The four DBNF minterm particles sum to `1` in `MvPolynomial (Fin 2) (ZMod 2)`. -/
theorem sum_particles_eq_one :
    particlePQ + particlePNotQ + particleNotPQ + particleNotPNotQ = 1 := by
  calc particlePQ + particlePNotQ + particleNotPQ + particleNotPNotQ
      = 4 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          2 * (MvPolynomial.X 0 + MvPolynomial.X 1) + 1 := by
          rw [particlePQ_def, particlePNotQ_def, particleNotPQ_def, particleNotPNotQ_def]; ring
    _ = 2 * (2 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          (MvPolynomial.X 0 + MvPolynomial.X 1)) + 1 := by ring
    _ = 1 := by rw [mvPoly_two_eq_zero, zero_mul, zero_add]

/-- Sum of the three positive DBNF minterm particles:
`pq + p(q + 1) + (p + 1)q = (p + 1)(q + 1) + 1`. -/
theorem particlePQ_add_particlePNotQ_add_particleNotPQ :
    particlePQ + particlePNotQ + particleNotPQ =
      (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1 := by
  calc particlePQ + particlePNotQ + particleNotPQ
      = ((MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) +
          2 * (MvPolynomial.X 0 * MvPolynomial.X 1 - 1) := by
          rw [particlePQ_def, particlePNotQ_def, particleNotPQ_def]; ring
    _ = (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1 := by
          rw [mvPoly_two_eq_zero, zero_mul, add_zero]

/-- Section 3 De Morgan polynomial identity: applying `BooleanFunction.polyInputPullback`
(`Xᵢ ↦ Xᵢ + 1`) and output complementation (`+ 1`) to `(X 0 + 1) * (X 1 + 1) + 1` recovers
`X 0 * X 1`. -/
theorem polyInputPullback_not_or_eq_and :
    (BooleanFunction.polyInputPullback ((MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1) + 1) +
        1 : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have h11 : (1 : MvPolynomial (Fin 2) (ZMod 2)) + 1 = 0 := mvPoly_add_self 1
  simp only [BooleanFunction.polyInputPullback_def, map_add, map_mul, map_one,
    MvPolynomial.aeval_X, add_assoc, h11, add_zero]

/-- Biconditional DBNF minterm decomposition: `pq + (p + 1)(q + 1) = p + q + 1`. -/
theorem particlePQ_add_particleNotPNotQ :
    particlePQ + particleNotPNotQ = MvPolynomial.X 0 + MvPolynomial.X 1 + 1 := by
  calc particlePQ + particleNotPNotQ
      = (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) +
          2 * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
          rw [particlePQ_def, particleNotPNotQ_def]; ring
    _ = MvPolynomial.X 0 + MvPolynomial.X 1 + 1 := by
          rw [mvPoly_two_eq_zero, zero_mul, add_zero]

/-- Exclusive-or DBNF minterm decomposition: `p(q + 1) + (p + 1)q = p + q`. -/
theorem particlePNotQ_add_particleNotPQ :
    particlePNotQ + particleNotPQ = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  calc particlePNotQ + particleNotPQ
      = (MvPolynomial.X 0 + MvPolynomial.X 1) +
          2 * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
          rw [particlePNotQ_def, particleNotPQ_def]; ring
    _ = MvPolynomial.X 0 + MvPolynomial.X 1 := by
          rw [mvPoly_two_eq_zero, zero_mul, add_zero]

end QuadraticHouse

/-! ### Part 3: Compatible Selector Pairs, 24 Selector Bases, and 48 Dual PBNF Spaces -/

section CompatibleSelectorsAndDualSpaces

/-- Two 4-place vectors `s₁, s₂ : Fin 4 → ZMod 2` form a compatible selector pair if both are
weight-`2` selector vectors, they are distinct (`s₁ ≠ s₂`), and they are not complements
(`s₁ + s₂ ≠ 1`). -/
def IsCompatibleSelectorPair (s₁ s₂ : Fin 4 → ZMod 2) : Prop :=
  IsSelectorVec s₁ ∧ IsSelectorVec s₂ ∧ s₁ ≠ s₂ ∧ s₁ + s₂ ≠ 1
lemma isCompatibleSelectorPair_def (s₁ s₂ : Fin 4 → ZMod 2) :
    IsCompatibleSelectorPair s₁ s₂ =
      (IsSelectorVec s₁ ∧ IsSelectorVec s₂ ∧ s₁ ≠ s₂ ∧ s₁ + s₂ ≠ 1) := rfl
@[simp, grind =] lemma isCompatibleSelectorPair_iff (s₁ s₂ : Fin 4 → ZMod 2) :
    IsCompatibleSelectorPair s₁ s₂ ↔
      IsSelectorVec s₁ ∧ IsSelectorVec s₂ ∧ s₁ ≠ s₂ ∧ s₁ + s₂ ≠ 1 := Iff.rfl

/-- Decidability of `IsCompatibleSelectorPair`. -/
instance instDecidableIsCompatibleSelectorPair (s₁ s₂ : Fin 4 → ZMod 2) :
    Decidable (IsCompatibleSelectorPair s₁ s₂) :=
  decidable_of_iff (vec4HammingWeight s₁ = 2 ∧ vec4HammingWeight s₂ = 2 ∧ s₁ ≠ s₂ ∧ s₁ + s₂ ≠ 1)
    (by simp only [isCompatibleSelectorPair_iff, isSelectorVec_iff])

/-- Compatibility of the standard selector pair `(p, q) = (selectorP 0, selectorQ 0)`. -/
theorem isCompatible_p_q : IsCompatibleSelectorPair (selectorP 0) (selectorQ 0) := by
  rw [isCompatibleSelectorPair_iff, isSelectorVec_iff, isSelectorVec_iff, vec4HammingWeight_def,
    vec4HammingWeight_def]; decide

/-- Compatibility of the negated selector pair `(p', q') = (selectorP 2, selectorQ 1)`. -/
theorem isCompatible_notP_notQ : IsCompatibleSelectorPair (selectorP 2) (selectorQ 1) := by
  rw [isCompatibleSelectorPair_iff, isSelectorVec_iff, isSelectorVec_iff, vec4HammingWeight_def,
    vec4HammingWeight_def]; decide

/-- Compatibility of the hybrid selector pair `(p, q') = (selectorP 0, selectorQ 1)`. -/
theorem isCompatible_p_notQ : IsCompatibleSelectorPair (selectorP 0) (selectorQ 1) := by
  rw [isCompatibleSelectorPair_iff, isSelectorVec_iff, isSelectorVec_iff, vec4HammingWeight_def,
    vec4HammingWeight_def]; decide

/-- Compatibility of the hybrid selector pair `(p', q) = (selectorP 2, selectorQ 0)`. -/
theorem isCompatible_notP_q : IsCompatibleSelectorPair (selectorP 2) (selectorQ 0) := by
  rw [isCompatibleSelectorPair_iff, isSelectorVec_iff, isSelectorVec_iff, vec4HammingWeight_def,
    vec4HammingWeight_def]; decide

private lemma mem_allSelectorVecs_iff (s : Fin 4 → ZMod 2) :
    s ∈ allSelectorVecs ↔ IsSelectorVec s := by
  rw [allSelectorVecs_def, isSelectorVec_iff_mem]

private lemma selector_pair_bijective_on_six :
    ∀ s₁ ∈ allSelectorVecs, ∀ s₂ ∈ allSelectorVecs,
      (s₁ ≠ s₂ ∧ s₁ + s₂ ≠ 1) ↔
        Function.Injective (fun k : Fin 4 ↦ (![s₁ k, s₂ k] : Fin 2 → ZMod 2)) := by
  rw [allSelectorVecs_def]; decide

/-- Two 4-vectors `s₁, s₂ : Fin 4 → ZMod 2` form a compatible selector pair if and only if the
evaluation map `k ↦ ![s₁ k, s₂ k]` is a bijection `Fin 4 → (Fin 2 → ZMod 2)`, partitioning the
four truth-table positions into all four truth-value pairs `(1, 1), (1, 0), (0, 1), (0, 0)`. -/
theorem isCompatibleSelectorPair_iff_bijective (s₁ s₂ : Fin 4 → ZMod 2) :
    IsCompatibleSelectorPair s₁ s₂ ↔
      Function.Bijective (fun k : Fin 4 ↦ (![s₁ k, s₂ k] : Fin 2 → ZMod 2)) := by
  have hcard : Fintype.card (Fin 4) = Fintype.card (Fin 2 → ZMod 2) := by simp [ZMod.card]
  rw [Fintype.bijective_iff_injective_and_card, and_iff_left hcard]
  refine ⟨fun h ↦ ?_, fun hinj ↦ ?_⟩
  · rcases (isCompatibleSelectorPair_iff _ _).mp h with ⟨hs₁, hs₂, hne, hsum⟩
    exact (selector_pair_bijective_on_six s₁ ((mem_allSelectorVecs_iff s₁).mpr hs₁)
      s₂ ((mem_allSelectorVecs_iff s₂).mpr hs₂)).mp ⟨hne, hsum⟩
  · let e : Fin 4 ≃ (Fin 2 → ZMod 2) :=
      Equiv.ofBijective (fun k : Fin 4 ↦ (![s₁ k, s₂ k] : Fin 2 → ZMod 2))
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)
    have hproj : ∀ (s : Fin 4 → ZMod 2) (j : Fin 2),
        (∀ k : Fin 4, e k j = s k) → IsSelectorVec s := fun s j hsj ↦ by
      rw [isSelectorVec_iff, vec4HammingWeight_def]
      have hbij : (Finset.univ.filter fun k : Fin 4 ↦ s k = 1).card =
          (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ x j = 1).card :=
        Finset.card_bij (fun k _ ↦ e k)
          (fun k hk ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hsj k).trans (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun x hx ↦ ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h0 : (e (e.symm x)) j = x j := congr_fun (e.apply_symm_apply x) j
            exact (hsj _).symm.trans (h0.trans (Finset.mem_filter.mp hx).2)⟩,
            e.apply_symm_apply x⟩)
      fin_cases j
      · exact hbij.trans (by decide)
      · exact hbij.trans (by decide)
    have hs₁ : IsSelectorVec s₁ := hproj s₁ 0 fun _ ↦ rfl
    have hs₂ : IsSelectorVec s₂ := hproj s₂ 1 fun _ ↦ rfl
    have hpair := (selector_pair_bijective_on_six s₁ ((mem_allSelectorVecs_iff s₁).mpr hs₁)
      s₂ ((mem_allSelectorVecs_iff s₂).mpr hs₂)).mpr hinj
    exact (isCompatibleSelectorPair_iff s₁ s₂).mpr ⟨hs₁, hs₂, hpair.1, hpair.2⟩

/-- There are exactly $6 \times 4 = 24$ ordered pairs of compatible selector vectors in
`(Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)`. -/
theorem card_compatibleSelectorPairs :
    (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ↦
      IsCompatibleSelectorPair p.1 p.2).card = 24 := by
  have hsub : (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) ↦
      IsCompatibleSelectorPair p.1 p.2) =
      (allSelectorVecs ×ˢ allSelectorVecs).filter fun p ↦ p.1 ≠ p.2 ∧ p.1 + p.2 ≠ 1 := by
    ext ⟨s₁, s₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      mem_allSelectorVecs_iff, isCompatibleSelectorPair_iff]
    tauto
  rw [hsub, allSelectorVecs_def]; decide

/-- The type of all $48$ dual PBNF family parameters `(s₁, s₂, a₀)` consisting of a compatible
selector pair `(s₁, s₂)` together with a truth-value reading `a₀ : ZMod 2`. -/
def DualPBNFSpace : Type :=
  { t : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) × ZMod 2 // IsCompatibleSelectorPair t.1 t.2.1 }
lemma dualPBNFSpace_def :
    DualPBNFSpace =
      { t : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) × ZMod 2 // IsCompatibleSelectorPair t.1 t.2.1 } :=
  rfl

/-- Decidable equality on `DualPBNFSpace`. -/
instance instDecidableEqDualPBNFSpace : DecidableEq DualPBNFSpace :=
  inferInstanceAs (DecidableEq { t : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) × ZMod 2 //
    IsCompatibleSelectorPair t.1 t.2.1 })

/-- Canonical `Fintype` instance on `DualPBNFSpace`. -/
instance instFintypeDualPBNFSpace : Fintype DualPBNFSpace :=
  inferInstanceAs (Fintype { t : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) × ZMod 2 //
    IsCompatibleSelectorPair t.1 t.2.1 })

/-- The standard base PBNF space `(selectorP 0, selectorQ 0, 1)` corresponding to $\mathcal{H}^* =
g(p, q, 1)$. -/
def baseDualSpace : DualPBNFSpace := ⟨(selectorP 0, selectorQ 0, 1), isCompatible_p_q⟩
lemma baseDualSpace_def : baseDualSpace = ⟨(selectorP 0, selectorQ 0, 1), isCompatible_p_q⟩ := rfl

/-- There are exactly $48$ dual PBNF spaces (`24` compatible selector bases $\times$ `2` truth
readings). -/
theorem card_dualPBNFSpace : Fintype.card DualPBNFSpace = 48 := by
  let e : DualPBNFSpace ≃
      { p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) // IsCompatibleSelectorPair p.1 p.2 } × ZMod 2 :=
    { toFun := fun ⟨⟨s₁, s₂, a₀⟩, hs⟩ ↦ (⟨(s₁, s₂), hs⟩, a₀)
      invFun := fun ⟨⟨⟨s₁, s₂⟩, hs⟩, a₀⟩ ↦ ⟨(s₁, s₂, a₀), hs⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype,
    card_compatibleSelectorPairs, ZMod.card]

/-- Excluding the standard base space `baseDualSpace`, there are `47` dual PBNF spaces. -/
theorem card_erase_baseDualSpace : (Finset.univ.erase baseDualSpace).card = 47 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ baseDualSpace), Finset.card_univ,
    card_dualPBNFSpace]

end CompatibleSelectorsAndDualSpaces

/-! ### Part 4: Intrinsic PBNF Family Bijection (`g`), Fiber (`g⁻¹`), and Principal/Hybrid Maps -/

section PBNFTransformAndFamilies

/-- Coordinate equivalence `Fin 4 ≃ (Fin 2 → ZMod 2)` induced by a compatible selector pair
`hs : IsCompatibleSelectorPair s₁ s₂`, sending `k ↦ ![s₁ k, s₂ k]`. -/
noncomputable def selectorPairEquiv {s₁ s₂ : Fin 4 → ZMod 2}
    (hs : IsCompatibleSelectorPair s₁ s₂) : Fin 4 ≃ (Fin 2 → ZMod 2) :=
  Equiv.ofBijective (fun k : Fin 4 ↦ (![s₁ k, s₂ k] : Fin 2 → ZMod 2))
    ((isCompatibleSelectorPair_iff_bijective s₁ s₂).mp hs)

lemma selectorPairEquiv_def {s₁ s₂ : Fin 4 → ZMod 2} (hs : IsCompatibleSelectorPair s₁ s₂) :
    selectorPairEquiv hs =
      Equiv.ofBijective (fun k : Fin 4 ↦ (![s₁ k, s₂ k] : Fin 2 → ZMod 2))
        ((isCompatibleSelectorPair_iff_bijective s₁ s₂).mp hs) := rfl

@[simp, grind =] lemma selectorPairEquiv_apply {s₁ s₂ : Fin 4 → ZMod 2}
    (hs : IsCompatibleSelectorPair s₁ s₂) (k : Fin 4) :
    selectorPairEquiv hs k = ![s₁ k, s₂ k] := rfl

/-- Intrinsic binary PBNF family bijection $g(s_1, s_2, a_0) : (\mathrm{Bool} \to \mathrm{Bool} \to
\mathrm{Bool}) \simeq \mathrm{QuadraticHouse}$ constructed via `BooleanFunction.anfPoly`. -/
noncomputable def pbnfFamilyEquiv {s₁ s₂ : Fin 4 → ZMod 2}
    (hs : IsCompatibleSelectorPair s₁ s₂) (a₀ : ZMod 2) :
    (Bool → Bool → Bool) ≃ QuadraticHouse where
  toFun op :=
    ⟨BooleanFunction.anfPoly fun x : Fin 2 → ZMod 2 ↦
        binaryOpNumberString op ((selectorPairEquiv hs).symm x) + (1 + a₀),
      BooleanFunction.isMultilinearPoly_anfPoly _⟩
  invFun P :=
    binaryOpNumberString.symm fun k : Fin 4 ↦ MvPolynomial.eval ![s₁ k, s₂ k] P.1 + (1 + a₀)
  left_inv op := by
    apply binaryOpNumberString.injective
    rw [Equiv.apply_symm_apply]; ext k; dsimp only; rw [BooleanFunction.eval_anfPoly]
    have hsymm : (selectorPairEquiv hs).symm ![s₁ k, s₂ k] = k :=
      (selectorPairEquiv hs).symm_apply_apply k
    rw [hsymm, zmod2_add_cancel_right]
  right_inv P := by
    ext1; dsimp only
    refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
      (BooleanFunction.isMultilinearPoly_anfPoly _) P.2 fun x ↦ ?_
    rw [BooleanFunction.eval_anfPoly, Equiv.apply_symm_apply, zmod2_add_cancel_right]
    have hx : ![s₁ ((selectorPairEquiv hs).symm x), s₂ ((selectorPairEquiv hs).symm x)] = x :=
      (selectorPairEquiv hs).apply_symm_apply x
    rw [hx]

lemma pbnfFamilyEquiv_def {s₁ s₂ : Fin 4 → ZMod 2} (hs : IsCompatibleSelectorPair s₁ s₂)
    (a₀ : ZMod 2) (op : Bool → Bool → Bool) :
    (pbnfFamilyEquiv hs a₀ op).1 =
      BooleanFunction.anfPoly fun x : Fin 2 → ZMod 2 ↦
        binaryOpNumberString op ((selectorPairEquiv hs).symm x) + (1 + a₀) := rfl

/-- Defining evaluation property of `pbnfFamilyEquiv`: at each truth-table row `k : Fin 4`,
evaluating `(pbnfFamilyEquiv hs a₀ op).1` at `![s₁ k, s₂ k]` recovers
`binaryOpNumberString op k + (1 + a₀)`. -/
theorem eval_pbnfFamilyEquiv {s₁ s₂ : Fin 4 → ZMod 2} (hs : IsCompatibleSelectorPair s₁ s₂)
    (a₀ : ZMod 2) (op : Bool → Bool → Bool) (k : Fin 4) :
    MvPolynomial.eval ![s₁ k, s₂ k] (pbnfFamilyEquiv hs a₀ op).1 =
      binaryOpNumberString op k + (1 + a₀) := by
  rw [pbnfFamilyEquiv_def, BooleanFunction.eval_anfPoly]
  have hsymm : (selectorPairEquiv hs).symm ![s₁ k, s₂ k] = k :=
    (selectorPairEquiv hs).symm_apply_apply k
  rw [hsymm]

/-- The PBNF fiber (pullback) bijection $g^{-1} : \mathrm{QuadraticHouse} \simeq (\mathrm{Bool} \to
\mathrm{Bool} \to \mathrm{Bool})$, defined as the inverse of `pbnfFamilyEquiv hs a₀`. -/
noncomputable def pbnfFiber {s₁ s₂ : Fin 4 → ZMod 2}
    (hs : IsCompatibleSelectorPair s₁ s₂) (a₀ : ZMod 2) :
    QuadraticHouse ≃ (Bool → Bool → Bool) :=
  (pbnfFamilyEquiv hs a₀).symm
lemma pbnfFiber_def {s₁ s₂ : Fin 4 → ZMod 2} (hs : IsCompatibleSelectorPair s₁ s₂) (a₀ : ZMod 2) :
    pbnfFiber hs a₀ = (pbnfFamilyEquiv hs a₀).symm := rfl
@[simp, grind =] lemma pbnfFiber_pbnfFamilyEquiv {s₁ s₂ : Fin 4 → ZMod 2}
    (hs : IsCompatibleSelectorPair s₁ s₂) (a₀ : ZMod 2) (op : Bool → Bool → Bool) :
    pbnfFiber hs a₀ (pbnfFamilyEquiv hs a₀ op) = op := (pbnfFamilyEquiv hs a₀).symm_apply_apply op
@[simp, grind =] lemma pbnfFamilyEquiv_pbnfFiber {s₁ s₂ : Fin 4 → ZMod 2}
    (hs : IsCompatibleSelectorPair s₁ s₂) (a₀ : ZMod 2) (P : QuadraticHouse) :
    pbnfFamilyEquiv hs a₀ (pbnfFiber hs a₀ P) = P := (pbnfFamilyEquiv hs a₀).apply_symm_apply P

/-- Shifting the truth-reading parameter `a₀ ↦ a₀ + 1` adds `1` to the PBNF polynomial. -/
theorem pbnfFamilyEquiv_add_one {s₁ s₂ : Fin 4 → ZMod 2} (hs : IsCompatibleSelectorPair s₁ s₂)
    (a₀ : ZMod 2) (op : Bool → Bool → Bool) :
    (pbnfFamilyEquiv hs (a₀ + 1) op).1 = (pbnfFamilyEquiv hs a₀ op).1 + 1 := by
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (pbnfFamilyEquiv hs (a₀ + 1) op).2 (pbnfFamilyEquiv hs a₀ op + 1).2 fun x ↦ ?_
  obtain ⟨k, rfl⟩ := (selectorPairEquiv hs).surjective x
  rw [selectorPairEquiv_apply, eval_pbnfFamilyEquiv]
  change _ = MvPolynomial.eval ![s₁ k, s₂ k] ((pbnfFamilyEquiv hs a₀ op).1 + 1)
  rw [map_add, map_one, eval_pbnfFamilyEquiv]; ring

/-- Negating a binary Boolean operator pointwise adds `1` to its PBNF polynomial in every family. -/
theorem pbnfFamilyEquiv_not {s₁ s₂ : Fin 4 → ZMod 2} (hs : IsCompatibleSelectorPair s₁ s₂)
    (a₀ : ZMod 2) (op : Bool → Bool → Bool) :
    (pbnfFamilyEquiv hs a₀ (fun a b ↦ !(op a b))).1 = (pbnfFamilyEquiv hs a₀ op).1 + 1 := by
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (pbnfFamilyEquiv hs a₀ (fun a b ↦ !(op a b))).2 (pbnfFamilyEquiv hs a₀ op + 1).2 fun x ↦ ?_
  obtain ⟨k, rfl⟩ := (selectorPairEquiv hs).surjective x
  rw [selectorPairEquiv_apply, eval_pbnfFamilyEquiv]
  change _ = MvPolynomial.eval ![s₁ k, s₂ k] ((pbnfFamilyEquiv hs a₀ op).1 + 1)
  rw [map_add, map_one, eval_pbnfFamilyEquiv, binaryOpNumberString_not, Pi.add_apply, Pi.one_apply]
  ring

/-- Bundled PBNF equivalence for the Normal Family $\mathcal{H}^* = g(p, q, 1)$. -/
noncomputable def pbnfNormalEquiv : (Bool → Bool → Bool) ≃ QuadraticHouse :=
  pbnfFamilyEquiv isCompatible_p_q 1
lemma pbnfNormalEquiv_def : pbnfNormalEquiv = pbnfFamilyEquiv isCompatible_p_q 1 := rfl

/-- Bundled PBNF equivalence for the Complement Family $\mathcal{H}' = g(p, q, 0)$. -/
noncomputable def pbnfComplementEquiv : (Bool → Bool → Bool) ≃ QuadraticHouse :=
  pbnfFamilyEquiv isCompatible_p_q 0
lemma pbnfComplementEquiv_def : pbnfComplementEquiv = pbnfFamilyEquiv isCompatible_p_q 0 := rfl

/-- Bundled PBNF equivalence for the Pullback Family $\mathcal{H}'' = g(p', q', 1)$. -/
noncomputable def pbnfPullbackEquiv : (Bool → Bool → Bool) ≃ QuadraticHouse :=
  pbnfFamilyEquiv isCompatible_notP_notQ 1
lemma pbnfPullbackEquiv_def : pbnfPullbackEquiv = pbnfFamilyEquiv isCompatible_notP_notQ 1 := rfl

/-- Bundled PBNF equivalence for the Pullback Complement Family
$\mathcal{H}^{**} = g(p', q', 0)$. -/
noncomputable def pbnfPullbackComplEquiv : (Bool → Bool → Bool) ≃ QuadraticHouse :=
  pbnfFamilyEquiv isCompatible_notP_notQ 0
lemma pbnfPullbackComplEquiv_def :
    pbnfPullbackComplEquiv = pbnfFamilyEquiv isCompatible_notP_notQ 0 := rfl

/-- Polynomial transform of the Normal Family $\mathcal{H}^* = g(p, q, 1)$. -/
noncomputable def pbnfNormal (op : Bool → Bool → Bool) : MvPolynomial (Fin 2) (ZMod 2) :=
  (pbnfNormalEquiv op).1
lemma pbnfNormal_def (op : Bool → Bool → Bool) : pbnfNormal op = (pbnfNormalEquiv op).1 := rfl

/-- Polynomial transform of the Complement Family $\mathcal{H}' = g(p, q, 0)$. -/
noncomputable def pbnfComplement (op : Bool → Bool → Bool) : MvPolynomial (Fin 2) (ZMod 2) :=
  (pbnfComplementEquiv op).1
lemma pbnfComplement_def (op : Bool → Bool → Bool) :
    pbnfComplement op = (pbnfComplementEquiv op).1 := rfl

/-- Polynomial transform of the Pullback Family $\mathcal{H}'' = g(p', q', 1)$. -/
noncomputable def pbnfPullback (op : Bool → Bool → Bool) : MvPolynomial (Fin 2) (ZMod 2) :=
  (pbnfPullbackEquiv op).1
lemma pbnfPullback_def (op : Bool → Bool → Bool) :
    pbnfPullback op = (pbnfPullbackEquiv op).1 := rfl

/-- Polynomial transform of the Pullback Complement Family $\mathcal{H}^{**} = g(p', q', 0)$. -/
noncomputable def pbnfPullbackCompl (op : Bool → Bool → Bool) : MvPolynomial (Fin 2) (ZMod 2) :=
  (pbnfPullbackComplEquiv op).1
lemma pbnfPullbackCompl_def (op : Bool → Bool → Bool) :
    pbnfPullbackCompl op = (pbnfPullbackComplEquiv op).1 := rfl

/-- Polynomial transform of the hybrid family $g(p, q', 1)$. -/
noncomputable def pbnfHybridPQCompl1 (op : Bool → Bool → Bool) : MvPolynomial (Fin 2) (ZMod 2) :=
  (pbnfFamilyEquiv isCompatible_p_notQ 1 op).1
lemma pbnfHybridPQCompl1_def (op : Bool → Bool → Bool) :
    pbnfHybridPQCompl1 op = (pbnfFamilyEquiv isCompatible_p_notQ 1 op).1 := rfl

/-- Polynomial transform of the hybrid family $g(p, q', 0)$. -/
noncomputable def pbnfHybridPQCompl0 (op : Bool → Bool → Bool) : MvPolynomial (Fin 2) (ZMod 2) :=
  (pbnfFamilyEquiv isCompatible_p_notQ 0 op).1
lemma pbnfHybridPQCompl0_def (op : Bool → Bool → Bool) :
    pbnfHybridPQCompl0 op = (pbnfFamilyEquiv isCompatible_p_notQ 0 op).1 := rfl

/-- `pbnfComplement` shifts `pbnfNormal` by `+ 1`. -/
theorem pbnfComplement_eq_add_one (op : Bool → Bool → Bool) :
    pbnfComplement op = pbnfNormal op + 1 := by
  have h := pbnfFamilyEquiv_add_one isCompatible_p_q 1 op
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at h; exact h

/-- `pbnfPullbackCompl` shifts `pbnfPullback` by `+ 1`. -/
theorem pbnfPullbackCompl_eq_add_one (op : Bool → Bool → Bool) :
    pbnfPullbackCompl op = pbnfPullback op + 1 := by
  have h := pbnfFamilyEquiv_add_one isCompatible_notP_notQ 1 op
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at h; exact h

/-- `BooleanFunction.polyInputPullback` (`Xᵢ ↦ Xᵢ + 1`) maps `pbnfNormal` (`g(p, q, 1)`) to
`pbnfPullback` (`g(p', q', 1)`). -/
theorem pbnfPullback_eq_polyInputPullback (op : Bool → Bool → Bool) :
    pbnfPullback op = BooleanFunction.polyInputPullback (pbnfNormal op) := by
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (pbnfPullbackEquiv op).2 (pbnfNormalEquiv op).2.polyInputPullback fun x ↦ ?_
  obtain ⟨k, rfl⟩ := (selectorPairEquiv isCompatible_notP_notQ).surjective x
  have hshift : (fun i : Fin 2 ↦ ![selectorP 2 k, selectorQ 1 k] i + 1) =
      ![selectorP 0 k, selectorQ 0 k] := by
    ext i; fin_cases i
    · exact congr_fun selectorP_two_add_one k
    · exact congr_fun selectorQ_one_add_one k
  rw [selectorPairEquiv_apply, pbnfPullback_def, pbnfPullbackEquiv_def,
    eval_pbnfFamilyEquiv, BooleanFunction.eval_polyInputPullback, hshift, pbnfNormal_def,
    pbnfNormalEquiv_def, eval_pbnfFamilyEquiv]

/-- Church / De Morgan polynomial duality on `QuadraticHouse`: `pbnfPullbackCompl`
(`g(p', q', 0)`) equals `BooleanFunction.polyInputPullback (pbnfNormal op) + 1`. -/
theorem pbnfPullbackCompl_eq_polyInputPullback_add_one (op : Bool → Bool → Bool) :
    pbnfPullbackCompl op = BooleanFunction.polyInputPullback (pbnfNormal op) + 1 := by
  rw [pbnfPullbackCompl_eq_add_one, pbnfPullback_eq_polyInputPullback]

/-- `pbnfHybridPQCompl0` shifts `pbnfHybridPQCompl1` by `+ 1`. -/
theorem pbnfHybridPQCompl0_eq_add_one (op : Bool → Bool → Bool) :
    pbnfHybridPQCompl0 op = pbnfHybridPQCompl1 op + 1 := by
  have h := pbnfFamilyEquiv_add_one isCompatible_p_notQ 1 op
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at h; exact h

/-- Pointwise operator negation adds `1` in `pbnfNormal`. -/
theorem pbnfNormal_not (op : Bool → Bool → Bool) :
    pbnfNormal (fun a b ↦ !(op a b)) = pbnfNormal op + 1 :=
  pbnfFamilyEquiv_not isCompatible_p_q 1 op

/-- Pointwise exclusive-or of binary operators maps to polynomial addition in `pbnfNormal`. -/
theorem pbnfNormal_xor_pointwise (op₁ op₂ : Bool → Bool → Bool) :
    pbnfNormal (fun a b ↦ op₁ a b ^^ op₂ a b) = pbnfNormal op₁ + pbnfNormal op₂ := by
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (pbnfNormalEquiv _).2 (isMultilinearPoly_add (pbnfNormalEquiv op₁).2 (pbnfNormalEquiv op₂).2)
    fun x ↦ ?_
  obtain ⟨k, rfl⟩ := (selectorPairEquiv isCompatible_p_q).surjective x
  rw [selectorPairEquiv_apply, pbnfNormal_def, pbnfNormal_def, pbnfNormal_def, pbnfNormalEquiv_def,
    map_add, eval_pbnfFamilyEquiv, eval_pbnfFamilyEquiv, eval_pbnfFamilyEquiv,
    binaryOpNumberString_xor_pointwise, Pi.add_apply, show (1 + 1 : ZMod 2) = 0 by decide,
    add_zero, add_zero, add_zero]

/-- Pointwise conjunction of binary operators corresponds to multiplication of `pbnfNormal`
polynomials inside `CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))`. -/
theorem booleanization_pbnfNormal_and_pointwise (op₁ op₂ : Bool → Bool → Bool) :
    CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
        (pbnfNormal (fun a b ↦ op₁ a b && op₂ a b)) =
      CommRingCat.Booleanization.mk (MvPolynomial (Fin 2) (ZMod 2))
        (pbnfNormal op₁ * pbnfNormal op₂) := by
  apply BooleanFunction.booleanizationMvPolynomialEquiv.injective
  ext x
  obtain ⟨k, rfl⟩ := (selectorPairEquiv isCompatible_p_q).surjective x
  simp only [BooleanFunction.booleanizationMvPolynomialEquiv_apply_mk, selectorPairEquiv_apply,
    pbnfNormal_def, pbnfNormalEquiv_def, map_mul, eval_pbnfFamilyEquiv,
    binaryOpNumberString_and_pointwise, Pi.mul_apply, show (1 + 1 : ZMod 2) = 0 by decide,
    add_zero]

/-- Church / De Morgan operator duality `binaryOpDual` transforms `pbnfNormal` (`g(p, q, 1)`) into
`pbnfPullbackCompl` (`g(p', q', 0)`). -/
theorem pbnfPullbackCompl_eq_pbnfNormal_binaryOpDual (op : Bool → Bool → Bool) :
    pbnfPullbackCompl op = pbnfNormal (binaryOpDual op) := by
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (pbnfPullbackComplEquiv op).2 (pbnfNormalEquiv (binaryOpDual op)).2 fun x ↦ ?_
  obtain ⟨k, rfl⟩ := (selectorPairEquiv isCompatible_p_q).surjective x
  have hcomp : (![selectorP 0 k, selectorQ 0 k] : Fin 2 → ZMod 2) =
      ![selectorP 2 (3 - k), selectorQ 1 (3 - k)] := by
    fin_cases k <;> decide
  rw [selectorPairEquiv_apply, pbnfNormal_def, pbnfNormalEquiv_def, eval_pbnfFamilyEquiv, hcomp,
    pbnfPullbackCompl_def, pbnfPullbackComplEquiv_def, eval_pbnfFamilyEquiv]
  fin_cases k <;>
    simp only [Fin.reduceFinMk, Fin.isValue, binaryOpNumberString_apply, binaryOpDual_apply,
      binaryInput_zero, binaryInput_one, binaryInput_two, binaryInput_three, Bool.not_true,
      Bool.not_false, show (1 + 1 : ZMod 2) = 0 by decide, add_zero,
      show (1 + 0 : ZMod 2) = 1 by decide, show (3 - 0 : Fin 4) = 3 by decide,
      show (3 - 1 : Fin 4) = 2 by decide, show (3 - 2 : Fin 4) = 1 by decide,
      show (3 - 3 : Fin 4) = 0 by decide]
  · cases op false false <;> decide
  · cases op false true <;> decide
  · cases op true false <;> decide
  · cases op true true <;> decide

end PBNFTransformAndFamilies

end Papers.arxiv_2602_06272
