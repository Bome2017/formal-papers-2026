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
# Boolean Linear Polynomials, Singular Operators, and Extensions (`arXiv:2602.11848v1`, §4)

Formalizes the first half of Section 4 of Pelle Brooke Borgeke, *PBNF-transform as a formulation of
Propositional Calculus, II* (`arXiv:2602.11848v1`, Theorem 4.1 through Theorem 4.6,
`document.tex`, lines 212–250):
- enumeration of the four singular Boolean operators `{=, -, ¬, +}` over `ZMod 2`, truth-pair
  additive isomorphism `unaryTruthPairAddEquiv`, and unique linear PBNF normal form in
  $\mathcal{B}_1$;
- the four pairwise distinct dual unary PBNF spaces (`unaryPbnfNormal`, `unaryPbnfCompl`,
  `unaryPbnfPullback`, `unaryPbnfPullbackCompl`), multilinear bijections, and the transpose
  isomorphism `selectorGroupPAddEquivQ` (`Theorem 4.1`, `Eq. (4.3)`);
- involutive Klein four-group translation actions (`singularActUnary`, `singularActP`,
  `singularActQ`), `|`/`⇔` extensions (`extendedXorAct`, `extendedIffAct`), and composition
  `singularComp` (`Definition 4.2`, `Proposition 4.3`, `Remark 4.4`);
- coordinate lowering/lifting, $2 \times 2$ row stacking, non-distributivity, and
  creation–annihilation identities with the Theorem 4.6 proof typo witness
  (`Theorems 4.5` and `4.6`).

## Main declarations

- `univ_unaryBoolOps_eq`, `unaryTruthPairAddEquiv`, `existsUnique_linear_unaryPbnf`,
  `unaryPbnfNormal`, `unaryPbnfCompl`, `unaryPbnfPullback`, `unaryPbnfPullbackCompl`,
  `unaryPbnfNormalEquiv`, `unaryPbnfComplEquiv`, `unaryPbnfPullbackEquiv`,
  `unaryPbnfPullbackComplEquiv`, `nodup_unaryPbnfFamilies`, `selectorGroupP`, `selectorGroupQ`,
  `selectorGroupPAddEquivQ`.
- `singularActUnary_on_unaryIdOp`, `singularActUnary_shifts`, `singularActUnary_involutive`,
  `singularActP_involutive`, `singularActQ_involutive`, `extendedXorAct_involutive`,
  `extendedIffAct_involutive`, `singularActUnary_comp`, `singularActBinary_comp`.
- `unaryTruthPair_singularActUnary_create`, `unaryTruthPair_singularActUnary_annihil`,
  `unaryTruthPair_singularActUnary_not`, `matrix_stack_create_annihil_eq_transpose_projQOp`,
  `matrix_stack_annihil_create_eq_projPOp_add_ones`, `singular_value_add_ne_comp_act`,
  `annihil_add_add_create`, `annihil_add_create_self_cancel`,
  `annihil_add_create_self_cancel_add_one_ne_zero`.

## Source correspondence (`document.tex`, lines 212–250)

- Theorem 4.1 & Eq. (4.3)–(4.4) (`lines 213–218`): `univ_unaryBoolOps_eq` through
  `selectorGroupPAddEquivQ_generators`.
- Definition 4.2, Proposition 4.3, Klein 4-Group Table & Remark 4.4 (`lines 218–233`):
  `singularActUnary_on_unaryIdOp` through `singularActUnary_annihil_create_not`.
- Theorems 4.5 & 4.6 (`lines 233–250`): `unaryTruthPair_singularActUnary_create` through
  `annihil_add_create_self_cancel_add_one_ne_zero`.

## Formalization notes

1. **Dual pair display $op_{x_1, x_2}^{**}$ (`line 216`)**: repeats $op_{x_1, x_2}^*$; under
   `boolChurchDual` (`line 217`), `unaryIdOp` and `boolNotOp` have pairs `(1, 0)` and `(0, 1)`
   (`unaryTruthPair_boolChurchDual_ops`, `unaryTruthPair_boolChurchDual_ne`), so all four unary
   PBNF spaces are distinct (`nodup_unaryPbnfFamilies`).
2. **Theorem 4.6 proof (`line 250`)**: $\langle p_-, p_+ \rangle \circ \langle p_+, p_- \rangle = 0$
   holds (`annihil_add_create_self_cancel`); the final proof display appends `+ 1`, refuted by
   `annihil_add_create_self_cancel_add_one_ne_zero`.
-/

public section

namespace Papers.arxiv_2602_11848

open BooleanFunction

section Helpers
private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod2_act_comp (a b c d : ZMod 2) :
    a + (c + d) + (b + d) = a + (b + c + d + d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
private lemma add_shift_invol {α : Type*} [BooleanRing α] (s : α) : Function.Involutive (· + s) :=
  fun g ↦ by dsimp only; rw [add_assoc, BooleanRing.add_self, add_zero]
private lemma fin_one_vec_eta (x : Fin 1 → ZMod 2) : x = ![x 0] := by ext i; fin_cases i; rfl
private lemma unaryBoolOp_ext {u v : (Fin 1 → ZMod 2) → ZMod 2}
    (h1 : u ![1] = v ![1]) (h0 : u ![0] = v ![0]) : u = v := by
  ext x; rw [fin_one_vec_eta x]
  rcases zmod2_eq_zero_or_one (x 0) with hx | hx <;> simp only [hx, h1, h0]
private lemma unaryOp_ext {u v : (Fin 1 → ZMod 2) → ZMod 2}
    (h : u ![1] = v ![1] ∧ u ![0] = v ![0] := by decide) : u = v := unaryBoolOp_ext h.1 h.2
private lemma u4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : (Fin 1 → ZMod 2) → ZMod 2}
    (h1 : a₁ = b₁ := by exact unaryOp_ext) (h2 : a₂ = b₂ := by exact unaryOp_ext)
    (h3 : a₃ = b₃ := by exact unaryOp_ext) (h4 : a₄ = b₄ := by exact unaryOp_ext) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := ⟨h1, h2, h3, h4⟩
private lemma binaryBoolOp_ext {f g : (Fin 2 → ZMod 2) → ZMod 2}
    (h11 : f ![1, 1] = g ![1, 1]) (h10 : f ![1, 0] = g ![1, 0])
    (h01 : f ![0, 1] = g ![0, 1]) (h00 : f ![0, 0] = g ![0, 0]) : f = g := by
  ext x; rw [show x = ![x 0, x 1] by ext i; fin_cases i <;> rfl]
  rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;> simp only [hx0, hx1, h11, h10, h01, h00]
private lemma binOp_ext {f g : (Fin 2 → ZMod 2) → ZMod 2}
    (h : f ![1, 1] = g ![1, 1] ∧ f ![1, 0] = g ![1, 0] ∧
      f ![0, 1] = g ![0, 1] ∧ f ![0, 0] = g ![0, 0] := by decide) : f = g :=
  binaryBoolOp_ext h.1 h.2.1 h.2.2.1 h.2.2.2
end Helpers

/-! ### Singular Operators, Linear Polynomials $\mathcal{B}_1$, Theorem 4.1, and Selector Groups -/
section SingularOperatorsAndDualSpaces
/-- Enumeration of `Finset.univ` on `(Fin 1 → ZMod 2) → ZMod 2` by the four singular operators. -/
theorem univ_unaryBoolOps_eq : (Finset.univ : Finset ((Fin 1 → ZMod 2) → ZMod 2)) =
    {unaryIdOp, unaryAnnihilOp, boolNotOp, unaryCreateOp} := by
  ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases zmod2_eq_zero_or_one (u ![1]) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (u ![0]) with h0 | h0 <;>
    [exact Or.inr (Or.inl (unaryBoolOp_ext h1 h0));
     exact Or.inr (Or.inr (Or.inl (unaryBoolOp_ext h1 h0)));
     exact Or.inl (unaryBoolOp_ext h1 h0);
     exact Or.inr (Or.inr (Or.inr (unaryBoolOp_ext h1 h0)))]
/-- Truth pairs `(1, 0), (0, 0), (0, 1), (1, 1)` of the four singular operators in normal space. -/
theorem unaryTruthPair_ops :
    unaryTruthPair unaryIdOp = (1, 0) ∧ unaryTruthPair unaryAnnihilOp = (0, 0) ∧
      unaryTruthPair boolNotOp = (0, 1) ∧ unaryTruthPair unaryCreateOp = (1, 1) := by decide
/-- Output-complement (`op*`) and input-pullback (`op'`) truth pairs across the four singular
operators. -/
theorem unaryTruthPair_compl_and_pullback_ops :
    (unaryTruthPair (boolOutputCompl unaryIdOp) = (0, 1) ∧
      unaryTruthPair (boolOutputCompl unaryAnnihilOp) = (1, 1) ∧
      unaryTruthPair (boolOutputCompl unaryCreateOp) = (0, 0) ∧
      unaryTruthPair (boolOutputCompl boolNotOp) = (1, 0)) ∧
    (unaryTruthPair (boolInputPullback unaryIdOp) = (0, 1) ∧
      unaryTruthPair (boolInputPullback unaryAnnihilOp) = (0, 0) ∧
      unaryTruthPair (boolInputPullback unaryCreateOp) = (1, 1) ∧
      unaryTruthPair (boolInputPullback boolNotOp) = (1, 0)) := by decide
/-- Pullback-complement (`boolChurchDual`) truth pairs `=(1, 0), -(1, 1), +(0, 0), ¬(0, 1)`. -/
theorem unaryTruthPair_boolChurchDual_ops :
    unaryTruthPair (boolChurchDual unaryIdOp) = (1, 0) ∧
      unaryTruthPair (boolChurchDual unaryAnnihilOp) = (1, 1) ∧
      unaryTruthPair (boolChurchDual unaryCreateOp) = (0, 0) ∧
      unaryTruthPair (boolChurchDual boolNotOp) = (0, 1) := by decide
/-- Under `boolChurchDual`, `unaryIdOp` and `boolNotOp` do not have truth pairs `(0, 1)` and
`(1, 0)`. -/
theorem unaryTruthPair_boolChurchDual_ne :
    unaryTruthPair (boolChurchDual unaryIdOp) ≠ (0, 1) ∧
      unaryTruthPair (boolChurchDual boolNotOp) ≠ (1, 0) := by decide
/-- Additive isomorphism `((Fin 1 → ZMod 2) → ZMod 2) ≃+ (ZMod 2 × ZMod 2)` via truth pairs. -/
@[expose] def unaryTruthPairAddEquiv : ((Fin 1 → ZMod 2) → ZMod 2) ≃+ (ZMod 2 × ZMod 2) where
  toFun := unaryTruthPair
  invFun c x := (c.1 + c.2) * x 0 + c.2
  left_inv u := by
    ext x; rw [unaryTruthPair_apply, fin_one_vec_eta x]
    rcases zmod2_eq_zero_or_one (x 0) with hx | hx <;>
      simp only [hx, Matrix.cons_val_zero, mul_one, mul_zero, zero_add]
    rw [add_assoc, BooleanRing.add_self, add_zero]
  right_inv c := by rcases c with ⟨c1, c2⟩; fin_cases c1 <;> fin_cases c2 <;> decide
  map_add' _ _ := rfl
lemma unaryTruthPairAddEquiv_def : unaryTruthPairAddEquiv.toFun = unaryTruthPair := rfl
@[simp, grind =] lemma unaryTruthPairAddEquiv_apply (u : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryTruthPairAddEquiv u = unaryTruthPair u := rfl
@[simp, grind =] lemma unaryTruthPairAddEquiv_symm_apply (c : ZMod 2 × ZMod 2)
    (x : Fin 1 → ZMod 2) : unaryTruthPairAddEquiv.symm c x = (c.1 + c.2) * x 0 + c.2 := rfl
private lemma ml1_zero : IsMultilinearPoly (0 : MvPolynomial (Fin 1) (ZMod 2)) := by
  rw [isMultilinearPoly_iff]; intro m hm; simp at hm
private lemma ml1_one : IsMultilinearPoly (1 : MvPolynomial (Fin 1) (ZMod 2)) := by
  rw [isMultilinearPoly_iff]; intro m hm i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h0 <;> [(subst h0; simp); exact absurd rfl hm]
private lemma ml1_add {P Q : MvPolynomial (Fin 1) (ZMod 2)}
    (hP : IsMultilinearPoly P) (hQ : IsMultilinearPoly Q) : IsMultilinearPoly (P + Q) := by
  classical
  rw [isMultilinearPoly_iff] at hP hQ ⊢
  exact fun m hm i ↦ (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
    (fun h ↦ hP m h i) (fun h ↦ hQ m h i)
private lemma ml1_C_mul (c : ZMod 2) {P : MvPolynomial (Fin 1) (ZMod 2)}
    (hP : IsMultilinearPoly P) : IsMultilinearPoly (MvPolynomial.C c * P) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    [(rw [map_zero, zero_mul]; exact ml1_zero); (rw [map_one, one_mul]; exact hP)]
private lemma ml1_P : IsMultilinearPoly unaryPolyP := by
  rw [unaryPolyP_def, MvPolynomial.X, isMultilinearPoly_iff]; intro m hm i
  rcases Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm) with rfl
  fin_cases i; simp
/-- Unique linear PBNF representation `anfPoly u = C c.1 * unaryPolyP + C c.2`. -/
theorem existsUnique_linear_unaryPbnf (u : (Fin 1 → ZMod 2) → ZMod 2) :
    ∃! c : ZMod 2 × ZMod 2, anfPoly u = MvPolynomial.C c.1 * unaryPolyP + MvPolynomial.C c.2 := by
  refine ⟨(u ![1] + u ![0], u ![0]), ?_, fun ⟨c1, c2⟩ hc ↦ ?_⟩
  · have hC : IsMultilinearPoly (MvPolynomial.C (u ![0]) : MvPolynomial (Fin 1) (ZMod 2)) := by
      rw [← mul_one (MvPolynomial.C _)]; exact ml1_C_mul _ ml1_one
    refine eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly u)
      (ml1_add (ml1_C_mul _ ml1_P) hC) fun x ↦ ?_
    rw [eval_anfPoly, fin_one_vec_eta x]
    simp only [map_add, map_mul, MvPolynomial.eval_C, eval_unaryPolyP, Matrix.cons_val_zero]
    rcases zmod2_eq_zero_or_one (x 0) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (u ![1]) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (u ![0]) with h0 | h0 <;>
        simp [hx, h1, h0, show (1 : ZMod 2) + 1 = 0 by decide]
  · have hev : ∀ p : ZMod 2, u ![p] = c1 * p + c2 := fun p ↦ by
      simpa only [eval_anfPoly, map_add, map_mul, MvPolynomial.eval_C, eval_unaryPolyP,
        Matrix.cons_val_zero] using congrArg (MvPolynomial.eval ![p]) hc
    rw [show u ![0] = c2 by simpa using hev 0, show u ![1] = c1 + c2 by simpa using hev 1]
    rcases zmod2_eq_zero_or_one c1 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one c2 with rfl | rfl <;> decide
/-- Normal unary PBNF transform `f(p, 1)`, equal to `anfPoly u`. -/
@[expose] noncomputable def unaryPbnfNormal
    (u : (Fin 1 → ZMod 2) → ZMod 2) : MvPolynomial (Fin 1) (ZMod 2) := anfPoly u
lemma unaryPbnfNormal_def (u : (Fin 1 → ZMod 2) → ZMod 2) : unaryPbnfNormal u = anfPoly u := rfl
/-- Complement unary PBNF transform `f(p, 1')`, equal to `anfPoly (boolOutputCompl u)`. -/
@[expose] noncomputable def unaryPbnfCompl
    (u : (Fin 1 → ZMod 2) → ZMod 2) : MvPolynomial (Fin 1) (ZMod 2) :=
  anfPoly (boolOutputCompl u)
lemma unaryPbnfCompl_def (u : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryPbnfCompl u = anfPoly (boolOutputCompl u) := rfl
/-- Pullback unary PBNF transform `f(p', 1)`, equal to `anfPoly (boolInputPullback u)`. -/
@[expose] noncomputable def unaryPbnfPullback (u : (Fin 1 → ZMod 2) → ZMod 2) :
    MvPolynomial (Fin 1) (ZMod 2) := anfPoly (boolInputPullback u)
lemma unaryPbnfPullback_def (u : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryPbnfPullback u = anfPoly (boolInputPullback u) := rfl
/-- Pullback-complement unary PBNF transform `f(p', 0)`, equal to `anfPoly (boolChurchDual u)`. -/
@[expose] noncomputable def unaryPbnfPullbackCompl (u : (Fin 1 → ZMod 2) → ZMod 2) :
    MvPolynomial (Fin 1) (ZMod 2) := anfPoly (boolChurchDual u)
lemma unaryPbnfPullbackCompl_def (u : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryPbnfPullbackCompl u = anfPoly (boolChurchDual u) := rfl
/-- Multilinearity of all four unary PBNF transforms of `u`. -/
theorem isMultilinearPoly_unaryPbnf (u : (Fin 1 → ZMod 2) → ZMod 2) :
    IsMultilinearPoly (unaryPbnfNormal u) ∧ IsMultilinearPoly (unaryPbnfCompl u) ∧
      IsMultilinearPoly (unaryPbnfPullback u) ∧ IsMultilinearPoly (unaryPbnfPullbackCompl u) :=
  ⟨isMultilinearPoly_anfPoly _, isMultilinearPoly_anfPoly _,
   isMultilinearPoly_anfPoly _, isMultilinearPoly_anfPoly _⟩
@[simp, grind =] theorem eval_unaryPbnfNormal (u : (Fin 1 → ZMod 2) → ZMod 2)
    (x : Fin 1 → ZMod 2) : MvPolynomial.eval x (unaryPbnfNormal u) = u x := eval_anfPoly u x
@[simp, grind =] theorem eval_unaryPbnfCompl (u : (Fin 1 → ZMod 2) → ZMod 2)
    (x : Fin 1 → ZMod 2) : MvPolynomial.eval x (unaryPbnfCompl u) = u x + 1 := by
  rw [unaryPbnfCompl_def, eval_anfPoly, boolOutputCompl_apply]
@[simp, grind =] theorem eval_unaryPbnfPullback (u : (Fin 1 → ZMod 2) → ZMod 2)
    (x : Fin 1 → ZMod 2) : MvPolynomial.eval x (unaryPbnfPullback u) = u (fun i ↦ x i + 1) := by
  rw [unaryPbnfPullback_def, eval_anfPoly, boolInputPullback_apply]
@[simp, grind =] theorem eval_unaryPbnfPullbackCompl (u : (Fin 1 → ZMod 2) → ZMod 2)
    (x : Fin 1 → ZMod 2) :
    MvPolynomial.eval x (unaryPbnfPullbackCompl u) = u (fun i ↦ x i + 1) + 1 := by
  rw [unaryPbnfPullbackCompl_def, eval_anfPoly, boolChurchDual_apply]
/-- Complement unary PBNF shifts `unaryPbnfNormal` by `1`. -/
theorem unaryPbnfCompl_eq_add_one (u : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryPbnfCompl u = unaryPbnfNormal u + 1 := anfPoly_boolOutputCompl u
/-- Pullback unary PBNF applies `polyInputPullback` to `unaryPbnfNormal u`. -/
theorem unaryPbnfPullback_eq_polyInputPullback (u : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryPbnfPullback u = polyInputPullback (unaryPbnfNormal u) := anfPoly_boolInputPullback u
/-- Pullback-complement unary PBNF applies `polyInputPullback` and adds `1`. -/
theorem unaryPbnfPullbackCompl_eq_polyInputPullback_add_one (u : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryPbnfPullbackCompl u = polyInputPullback (unaryPbnfNormal u) + 1 := anfPoly_boolChurchDual u
/-- Injectivity of `unaryPbnfNormal`. -/
theorem unaryPbnfNormal_injective : Function.Injective unaryPbnfNormal := fun u v h ↦ by
  ext x; rw [← eval_unaryPbnfNormal u x, ← eval_unaryPbnfNormal v x, h]
/-- Injectivity of all four unary PBNF transforms. -/
theorem unaryPbnfFamilies_injective :
    Function.Injective unaryPbnfNormal ∧ Function.Injective unaryPbnfCompl ∧
      Function.Injective unaryPbnfPullback ∧ Function.Injective unaryPbnfPullbackCompl :=
  ⟨unaryPbnfNormal_injective, unaryPbnfNormal_injective.comp boolOutputCompl_involutive.injective,
   unaryPbnfNormal_injective.comp boolInputPullback_involutive.injective,
   unaryPbnfNormal_injective.comp boolChurchDual_involutive.injective⟩
/-- Bijection between unary operators and multilinear polynomials via `unaryPbnfNormal`. -/
@[expose] noncomputable def unaryPbnfNormalEquiv :
    ((Fin 1 → ZMod 2) → ZMod 2) ≃ {p : MvPolynomial (Fin 1) (ZMod 2) // IsMultilinearPoly p} where
  toFun u := ⟨unaryPbnfNormal u, isMultilinearPoly_anfPoly u⟩
  invFun P x := MvPolynomial.eval x P.1
  left_inv u := by ext x; exact eval_unaryPbnfNormal u x
  right_inv P := Subtype.ext (anfPoly_eval_eq_self P.2)
@[simp, grind =] lemma coe_unaryPbnfNormalEquiv_apply (u : (Fin 1 → ZMod 2) → ZMod 2) :
    (unaryPbnfNormalEquiv u : MvPolynomial (Fin 1) (ZMod 2)) = unaryPbnfNormal u := rfl
@[simp, grind =] lemma unaryPbnfNormalEquiv_symm_apply
    (P : {p : MvPolynomial (Fin 1) (ZMod 2) // IsMultilinearPoly p}) (x : Fin 1 → ZMod 2) :
    unaryPbnfNormalEquiv.symm P x = MvPolynomial.eval x P.1 := rfl
/-- Bijection between unary operators and multilinear polynomials via `unaryPbnfCompl`. -/
@[expose] noncomputable def unaryPbnfComplEquiv :
    ((Fin 1 → ZMod 2) → ZMod 2) ≃ {p : MvPolynomial (Fin 1) (ZMod 2) // IsMultilinearPoly p} :=
  (Equiv.mk boolOutputCompl boolOutputCompl boolOutputCompl_involutive
    boolOutputCompl_involutive).trans unaryPbnfNormalEquiv
@[simp, grind =] lemma coe_unaryPbnfComplEquiv_apply (u : (Fin 1 → ZMod 2) → ZMod 2) :
    (unaryPbnfComplEquiv u : MvPolynomial (Fin 1) (ZMod 2)) = unaryPbnfCompl u := rfl
@[simp, grind =] lemma unaryPbnfComplEquiv_symm_apply
    (P : {p : MvPolynomial (Fin 1) (ZMod 2) // IsMultilinearPoly p}) (x : Fin 1 → ZMod 2) :
    unaryPbnfComplEquiv.symm P x = MvPolynomial.eval x P.1 + 1 := boolOutputCompl_apply _ x
/-- Bijection between unary operators and multilinear polynomials via `unaryPbnfPullback`. -/
@[expose] noncomputable def unaryPbnfPullbackEquiv :
    ((Fin 1 → ZMod 2) → ZMod 2) ≃ {p : MvPolynomial (Fin 1) (ZMod 2) // IsMultilinearPoly p} :=
  (Equiv.mk boolInputPullback boolInputPullback boolInputPullback_involutive
    boolInputPullback_involutive).trans unaryPbnfNormalEquiv
@[simp, grind =] lemma coe_unaryPbnfPullbackEquiv_apply (u : (Fin 1 → ZMod 2) → ZMod 2) :
    (unaryPbnfPullbackEquiv u : MvPolynomial (Fin 1) (ZMod 2)) = unaryPbnfPullback u := rfl
@[simp, grind =] lemma unaryPbnfPullbackEquiv_symm_apply
    (P : {p : MvPolynomial (Fin 1) (ZMod 2) // IsMultilinearPoly p}) (x : Fin 1 → ZMod 2) :
    unaryPbnfPullbackEquiv.symm P x = MvPolynomial.eval (fun i ↦ x i + 1) P.1 :=
  boolInputPullback_apply _ x
/-- Bijection between unary operators and multilinear polynomials via `unaryPbnfPullbackCompl`. -/
@[expose] noncomputable def unaryPbnfPullbackComplEquiv :
    ((Fin 1 → ZMod 2) → ZMod 2) ≃ {p : MvPolynomial (Fin 1) (ZMod 2) // IsMultilinearPoly p} :=
  (Equiv.mk boolChurchDual boolChurchDual boolChurchDual_involutive
    boolChurchDual_involutive).trans unaryPbnfNormalEquiv
@[simp, grind =] lemma coe_unaryPbnfPullbackComplEquiv_apply (u : (Fin 1 → ZMod 2) → ZMod 2) :
    (unaryPbnfPullbackComplEquiv u : MvPolynomial (Fin 1) (ZMod 2)) = unaryPbnfPullbackCompl u :=
  rfl
@[simp, grind =] lemma unaryPbnfPullbackComplEquiv_symm_apply
    (P : {p : MvPolynomial (Fin 1) (ZMod 2) // IsMultilinearPoly p}) (x : Fin 1 → ZMod 2) :
    unaryPbnfPullbackComplEquiv.symm P x = MvPolynomial.eval (fun i ↦ x i + 1) P.1 + 1 :=
  boolChurchDual_apply _ x
private lemma uM {u : (Fin 1 → ZMod 2) → ZMod 2} : IsMultilinearPoly (anfPoly u) :=
  isMultilinearPoly_anfPoly u
private lemma eq_uP {Q P : MvPolynomial (Fin 1) (ZMod 2)} (hQ : IsMultilinearPoly Q)
    (hml : IsMultilinearPoly P) (heval : ∀ p : ZMod 2, MvPolynomial.eval ![p] Q =
      MvPolynomial.eval ![p] P := by
      intro p; simp only [eval_unaryPbnfNormal, eval_unaryPbnfCompl, eval_unaryPbnfPullback,
        eval_unaryPbnfPullbackCompl, map_add, map_one, map_zero, eval_unaryPolyP]
      fin_cases p <;> decide) : Q = P :=
  eq_of_isMultilinearPoly_of_eval_eq hQ hml fun x ↦ by rw [fin_one_vec_eta x, heval]
/-- Normal unary PBNF polynomials `(p, 0, p + 1, 1)` across all four singular operators. -/
theorem unaryPbnfNormal_ops :
    unaryPbnfNormal unaryIdOp = unaryPolyP ∧ unaryPbnfNormal unaryAnnihilOp = 0 ∧
      unaryPbnfNormal boolNotOp = unaryPolyP + 1 ∧ unaryPbnfNormal unaryCreateOp = 1 :=
  ⟨eq_uP uM ml1_P, eq_uP uM ml1_zero, eq_uP uM (ml1_add ml1_P ml1_one), eq_uP uM ml1_one⟩
/-- Complement unary PBNF polynomial `unaryPbnfCompl boolNotOp = unaryPolyP`. -/
theorem unaryPbnfCompl_boolNotOp : unaryPbnfCompl boolNotOp = unaryPolyP := eq_uP uM ml1_P
/-- Complement unary PBNF polynomials `(p + 1, 1, p, 0)` across all four singular operators. -/
theorem unaryPbnfCompl_ops :
    unaryPbnfCompl unaryIdOp = unaryPolyP + 1 ∧ unaryPbnfCompl unaryAnnihilOp = 1 ∧
      unaryPbnfCompl boolNotOp = unaryPolyP ∧ unaryPbnfCompl unaryCreateOp = 0 :=
  ⟨eq_uP uM (ml1_add ml1_P ml1_one), eq_uP uM ml1_one, unaryPbnfCompl_boolNotOp, eq_uP uM ml1_zero⟩
/-- Pullback unary PBNF polynomials `(p + 1, 0, p, 1)` across all four singular operators. -/
theorem unaryPbnfPullback_ops :
    unaryPbnfPullback unaryIdOp = unaryPolyP + 1 ∧ unaryPbnfPullback unaryAnnihilOp = 0 ∧
      unaryPbnfPullback boolNotOp = unaryPolyP ∧ unaryPbnfPullback unaryCreateOp = 1 :=
  ⟨eq_uP uM (ml1_add ml1_P ml1_one), eq_uP uM ml1_zero, eq_uP uM ml1_P, eq_uP uM ml1_one⟩
/-- Pullback-complement unary PBNF polynomials `(p, 1, p + 1, 0)` across all four operators. -/
theorem unaryPbnfPullbackCompl_ops :
    unaryPbnfPullbackCompl unaryIdOp = unaryPolyP ∧ unaryPbnfPullbackCompl unaryAnnihilOp = 1 ∧
      unaryPbnfPullbackCompl boolNotOp = unaryPolyP + 1 ∧
      unaryPbnfPullbackCompl unaryCreateOp = 0 :=
  ⟨eq_uP uM ml1_P, eq_uP uM ml1_one, eq_uP uM (ml1_add ml1_P ml1_one), eq_uP uM ml1_zero⟩
/-- Faithfulness of the Klein four-group duality action on unary PBNF transforms (`Fin 1`). -/
theorem anfPoly_boolDualityTransform_fin_one_inj {a b : ZMod 2 × ZMod 2}
    (h : (fun u : (Fin 1 → ZMod 2) → ZMod 2 ↦ anfPoly (boolDualityTransform a u)) =
      fun u ↦ anfPoly (boolDualityTransform b u)) : a = b := by
  have hab : ∀ u : (Fin 1 → ZMod 2) → ZMod 2, boolDualityTransform (a + b) u = u := fun u ↦ by
    rw [boolDualityTransform_add]
    exact (congrArg (boolDualityTransform a) (unaryPbnfNormal_injective (congr_fun h u))).symm.trans
      (boolDualityTransform_self a u)
  have hzero : a + b = 0 := boolDualityTransform_eq_self_forall_iff.mp hab
  have hb : b + b = 0 := Prod.ext (BooleanRing.add_self b.1) (BooleanRing.add_self b.2)
  calc a = a + (b + b) := by rw [hb, add_zero]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = b := by rw [hzero, zero_add]
/-- All four unary PBNF transform maps (`Normal`, `Compl`, `Pullback`, `PullbackCompl`) are
pairwise distinct. -/
theorem nodup_unaryPbnfFamilies :
    ([unaryPbnfNormal, unaryPbnfCompl, unaryPbnfPullback, unaryPbnfPullbackCompl] :
      List (((Fin 1 → ZMod 2) → ZMod 2) → MvPolynomial (Fin 1) (ZMod 2))).Nodup := by
  have h0 : unaryPbnfNormal = fun u ↦ anfPoly (boolDualityTransform (0, 0) u) := by
    ext u : 1; rw [unaryPbnfNormal_def, show ((0, 0) : ZMod 2 × ZMod 2) = 0 from rfl,
      boolDualityTransform_zero]
  have h1 : unaryPbnfCompl = fun u ↦ anfPoly (boolDualityTransform (0, 1) u) :=
    funext fun u ↦ by rw [unaryPbnfCompl_def, boolOutputCompl_def]
  have h2 : unaryPbnfPullback = fun u ↦ anfPoly (boolDualityTransform (1, 0) u) :=
    funext fun u ↦ by rw [unaryPbnfPullback_def, boolInputPullback_def]
  have h3 : unaryPbnfPullbackCompl = fun u ↦ anfPoly (boolDualityTransform (1, 1) u) :=
    funext fun u ↦ by rw [unaryPbnfPullbackCompl_def, boolChurchDual_def]
  have ne {a b : ZMod 2 × ZMod 2} (hab : a ≠ b := by decide) :
      (fun u : (Fin 1 → ZMod 2) → ZMod 2 ↦ anfPoly (boolDualityTransform a u)) ≠
        fun u ↦ anfPoly (boolDualityTransform b u) :=
    fun heq ↦ hab (anfPoly_boolDualityTransform_fin_one_inj heq)
  rw [h0, h1, h2, h3]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_or,
    not_false_eq_true, and_true]
  exact ⟨⟨ne, ne, ne⟩, ⟨ne, ne⟩, ne⟩
/-- Row-constancy characterization of `{contraOp, projPOp, negPOp, tautOp}`. -/
lemma mem_selectorSetP_iff {f : (Fin 2 → ZMod 2) → ZMod 2} :
    f ∈ ({contraOp, projPOp, negPOp, tautOp} : Set ((Fin 2 → ZMod 2) → ZMod 2)) ↔
      f ![1, 1] = f ![1, 0] ∧ f ![0, 1] = f ![0, 0] := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by rintro (rfl | rfl | rfl | rfl) <;> decide, fun ⟨h1, h0⟩ ↦ ?_⟩
  rcases zmod2_eq_zero_or_one (f ![1, 0]) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (f ![0, 0]) with hb | hb <;>
    [exact Or.inl (binaryBoolOp_ext (h1.trans ha) ha (h0.trans hb) hb);
     exact Or.inr (Or.inr (Or.inl (binaryBoolOp_ext (h1.trans ha) ha (h0.trans hb) hb)));
     exact Or.inr (Or.inl (binaryBoolOp_ext (h1.trans ha) ha (h0.trans hb) hb));
     exact Or.inr (Or.inr (Or.inr (binaryBoolOp_ext (h1.trans ha) ha (h0.trans hb) hb)))]
/-- Column-constancy characterization of `{contraOp, projQOp, negQOp, tautOp}`. -/
lemma mem_selectorSetQ_iff {f : (Fin 2 → ZMod 2) → ZMod 2} :
    f ∈ ({contraOp, projQOp, negQOp, tautOp} : Set ((Fin 2 → ZMod 2) → ZMod 2)) ↔
      f ![1, 1] = f ![0, 1] ∧ f ![1, 0] = f ![0, 0] := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by rintro (rfl | rfl | rfl | rfl) <;> decide, fun ⟨h1, h0⟩ ↦ ?_⟩
  rcases zmod2_eq_zero_or_one (f ![0, 1]) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (f ![0, 0]) with hb | hb <;>
    [exact Or.inl (binaryBoolOp_ext (h1.trans ha) (h0.trans hb) ha hb);
     exact Or.inr (Or.inr (Or.inl (binaryBoolOp_ext (h1.trans ha) (h0.trans hb) ha hb)));
     exact Or.inr (Or.inl (binaryBoolOp_ext (h1.trans ha) (h0.trans hb) ha hb));
     exact Or.inr (Or.inr (Or.inr (binaryBoolOp_ext (h1.trans ha) (h0.trans hb) ha hb)))]
/-- Additive subgroup $B_2 = \langle 0, p, p + 1, 1; + \rangle$ of first-selector operators. -/
@[expose] def selectorGroupP : AddSubgroup ((Fin 2 → ZMod 2) → ZMod 2) where
  carrier := {contraOp, projPOp, negPOp, tautOp}
  zero_mem' := mem_selectorSetP_iff.mpr ⟨rfl, rfl⟩
  add_mem' hf hg := mem_selectorSetP_iff.mpr
    ⟨by simp [(mem_selectorSetP_iff.mp hf).1, (mem_selectorSetP_iff.mp hg).1],
     by simp [(mem_selectorSetP_iff.mp hf).2, (mem_selectorSetP_iff.mp hg).2]⟩
  neg_mem' hf := by rwa [BooleanRing.neg_eq]
lemma carrier_selectorGroupP :
    (selectorGroupP : Set ((Fin 2 → ZMod 2) → ZMod 2)) = {contraOp, projPOp, negPOp, tautOp} := rfl
@[simp, grind =] lemma mem_selectorGroupP_iff {f : (Fin 2 → ZMod 2) → ZMod 2} :
    f ∈ selectorGroupP ↔ f = contraOp ∨ f = projPOp ∨ f = negPOp ∨ f = tautOp := Iff.rfl
/-- Additive subgroup $B_2^T = \langle 0, q, q + 1, 1; + \rangle$ of second-selector operators. -/
@[expose] def selectorGroupQ : AddSubgroup ((Fin 2 → ZMod 2) → ZMod 2) where
  carrier := {contraOp, projQOp, negQOp, tautOp}
  zero_mem' := mem_selectorSetQ_iff.mpr ⟨rfl, rfl⟩
  add_mem' hf hg := mem_selectorSetQ_iff.mpr
    ⟨by simp [(mem_selectorSetQ_iff.mp hf).1, (mem_selectorSetQ_iff.mp hg).1],
     by simp [(mem_selectorSetQ_iff.mp hf).2, (mem_selectorSetQ_iff.mp hg).2]⟩
  neg_mem' hf := by rwa [BooleanRing.neg_eq]
lemma carrier_selectorGroupQ :
    (selectorGroupQ : Set ((Fin 2 → ZMod 2) → ZMod 2)) = {contraOp, projQOp, negQOp, tautOp} := rfl
@[simp, grind =] lemma mem_selectorGroupQ_iff {f : (Fin 2 → ZMod 2) → ZMod 2} :
    f ∈ selectorGroupQ ↔ f = contraOp ∨ f = projQOp ∨ f = negQOp ∨ f = tautOp := Iff.rfl
/-- Matrix-transpose additive isomorphism `selectorGroupP ≃+ selectorGroupQ` (`B₂ ≅ B₂ᵀ`). -/
@[expose] def selectorGroupPAddEquivQ : selectorGroupP ≃+ selectorGroupQ where
  toFun f := ⟨binaryTruthMatrixEquiv.symm (binaryTruthMatrix f.1).transpose, by
    rcases mem_selectorSetP_iff.mp f.2 with ⟨h1, h0⟩; refine mem_selectorSetQ_iff.mpr ⟨?_, ?_⟩ <;>
      simp [binaryTruthMatrixEquiv_symm_apply, binaryTruthMatrix_apply,
        show (1 : ZMod 2) + 1 = 0 by decide, h1, h0]⟩
  invFun g := ⟨binaryTruthMatrixEquiv.symm (binaryTruthMatrix g.1).transpose, by
    rcases mem_selectorSetQ_iff.mp g.2 with ⟨h1, h0⟩; refine mem_selectorSetP_iff.mpr ⟨?_, ?_⟩ <;>
      simp [binaryTruthMatrixEquiv_symm_apply, binaryTruthMatrix_apply,
        show (1 : ZMod 2) + 1 = 0 by decide, h1, h0]⟩
  left_inv f := Subtype.ext (by
    simp [← binaryTruthMatrixEquiv_apply, Matrix.transpose_transpose])
  right_inv g := Subtype.ext (by
    simp [← binaryTruthMatrixEquiv_apply, Matrix.transpose_transpose])
  map_add' f₁ f₂ := Subtype.ext (by
    change binaryTruthMatrixEquiv.symm (binaryTruthMatrix (f₁.1 + f₂.1)).transpose =
      binaryTruthMatrixEquiv.symm (binaryTruthMatrix f₁.1).transpose +
        binaryTruthMatrixEquiv.symm (binaryTruthMatrix f₂.1).transpose
    rw [← binaryTruthMatrixAddEquiv_apply, map_add, Matrix.transpose_add,
      ← binaryTruthMatrixAddEquiv_symm_apply, map_add]; simp)
@[simp, grind =] lemma coe_selectorGroupPAddEquivQ_apply (f : selectorGroupP) :
    (selectorGroupPAddEquivQ f : (Fin 2 → ZMod 2) → ZMod 2) =
      binaryTruthMatrixEquiv.symm (binaryTruthMatrix f.1).transpose := rfl
@[simp, grind =] lemma coe_selectorGroupPAddEquivQ_symm_apply (g : selectorGroupQ) :
    (selectorGroupPAddEquivQ.symm g : (Fin 2 → ZMod 2) → ZMod 2) =
      binaryTruthMatrixEquiv.symm (binaryTruthMatrix g.1).transpose := rfl
/-- `selectorGroupPAddEquivQ` maps `(contraOp, projPOp, negPOp, tautOp)` to
`(contraOp, projQOp, negQOp, tautOp)`. -/
theorem selectorGroupPAddEquivQ_generators :
    (selectorGroupPAddEquivQ ⟨contraOp, Or.inl rfl⟩).1 = contraOp ∧
      (selectorGroupPAddEquivQ ⟨projPOp, Or.inr (Or.inl rfl)⟩).1 = projQOp ∧
      (selectorGroupPAddEquivQ ⟨negPOp, Or.inr (Or.inr (Or.inl rfl))⟩).1 = negQOp ∧
      (selectorGroupPAddEquivQ ⟨tautOp, Or.inr (Or.inr (Or.inr rfl))⟩).1 = tautOp :=
  ⟨binOp_ext, binOp_ext, binOp_ext, binOp_ext⟩
end SingularOperatorsAndDualSpaces

/-! ### Translation Actions, Involutivity, and Klein Four-Group Composition -/
section TranslationActionsAndKleinFourGroup
/-- Every singular operator `u` acting on `unaryIdOp` evaluates to `u` itself. -/
theorem singularActUnary_on_unaryIdOp (u : (Fin 1 → ZMod 2) → ZMod 2) :
    singularActUnary u unaryIdOp = u := by
  rw [singularActUnary_def, add_comm u unaryIdOp, ← add_assoc, BooleanRing.add_self, zero_add]
/-- Action values `=p = p`, `-p = 0`, `+p = 1`, and `¬p = p + 1` on `unaryIdOp`. -/
theorem singularActUnary_unaryIdOp_values :
    singularActUnary unaryIdOp unaryIdOp = unaryIdOp ∧
      singularActUnary unaryAnnihilOp unaryIdOp = unaryAnnihilOp ∧
      singularActUnary unaryCreateOp unaryIdOp = unaryCreateOp ∧
      singularActUnary boolNotOp unaryIdOp = boolNotOp :=
  ⟨singularActUnary_on_unaryIdOp _, singularActUnary_on_unaryIdOp _,
   singularActUnary_on_unaryIdOp _, singularActUnary_on_unaryIdOp _⟩
/-- Explicit shift formulas for `singularActUnary` across all four singular operators. -/
theorem singularActUnary_shifts (g : (Fin 1 → ZMod 2) → ZMod 2) :
    singularActUnary unaryIdOp g = g ∧ singularActUnary unaryAnnihilOp g = g + unaryIdOp ∧
      singularActUnary boolNotOp g = g + unaryCreateOp ∧
      singularActUnary unaryCreateOp g = g + boolNotOp :=
  ⟨by rw [singularActUnary_def, BooleanRing.add_self, add_zero], by ext x; simp,
   by ext x; simp only [singularActUnary_apply, boolNotOp_apply, Pi.add_apply, unaryCreateOp_apply]
      rw [add_right_comm (x 0) 1 (x 0), BooleanRing.add_self, zero_add],
   by ext x; simp [add_comm]⟩
/-- Coordinate shift values `(0, p, 1, p + 1)` and `(0, q, 1, q + 1)` on binary operators. -/
theorem singularShift_ops :
    (singularShiftP unaryIdOp = contraOp ∧ singularShiftP unaryAnnihilOp = projPOp ∧
      singularShiftP boolNotOp = tautOp ∧ singularShiftP unaryCreateOp = negPOp) ∧
    (singularShiftQ unaryIdOp = contraOp ∧ singularShiftQ unaryAnnihilOp = projQOp ∧
      singularShiftQ boolNotOp = tautOp ∧ singularShiftQ unaryCreateOp = negQOp) :=
  ⟨⟨binOp_ext, binOp_ext, binOp_ext, binOp_ext⟩, ⟨binOp_ext, binOp_ext, binOp_ext, binOp_ext⟩⟩
/-- Explicit shift formulas for `singularActP` and `singularActQ` across all singular operators. -/
theorem singularActBinary_shifts (g : (Fin 2 → ZMod 2) → ZMod 2) :
    (singularActP unaryIdOp g = g ∧ singularActP unaryAnnihilOp g = g + projPOp ∧
      singularActP boolNotOp g = g + tautOp ∧ singularActP unaryCreateOp g = g + negPOp) ∧
    (singularActQ unaryIdOp g = g ∧ singularActQ unaryAnnihilOp g = g + projQOp ∧
      singularActQ boolNotOp g = g + tautOp ∧ singularActQ unaryCreateOp g = g + negQOp) := by
  rcases singularShift_ops with ⟨⟨p0, p1, p2, p3⟩, ⟨q0, q1, q2, q3⟩⟩
  have hc : contraOp = 0 := binOp_ext
  exact ⟨⟨by rw [singularActP_def, p0, hc, add_zero], by rw [singularActP_def, p1],
          by rw [singularActP_def, p2], by rw [singularActP_def, p3]⟩,
         ⟨by rw [singularActQ_def, q0, hc, add_zero], by rw [singularActQ_def, q1],
          by rw [singularActQ_def, q2], by rw [singularActQ_def, q3]⟩⟩
/-- Every singular operator `u` acts involutively on unary operators via `singularActUnary`. -/
theorem singularActUnary_involutive (u : (Fin 1 → ZMod 2) → ZMod 2) :
    Function.Involutive (singularActUnary u) := add_shift_invol _
/-- Every singular operator `u` acts involutively on binary operators via `singularActP`. -/
theorem singularActP_involutive (u : (Fin 1 → ZMod 2) → ZMod 2) :
    Function.Involutive (singularActP u) := add_shift_invol _
/-- Every singular operator `u` acts involutively on binary operators via `singularActQ`. -/
theorem singularActQ_involutive (u : (Fin 1 → ZMod 2) → ZMod 2) :
    Function.Involutive (singularActQ u) := add_shift_invol _
/-- The extended exclusive-or translation `extendedXorAct` is involutive. -/
theorem extendedXorAct_involutive : Function.Involutive extendedXorAct := add_shift_invol _
/-- The extended biconditional translation `extendedIffAct` is involutive. -/
theorem extendedIffAct_involutive : Function.Involutive extendedIffAct := add_shift_invol _
/-- Action of `extendedXorAct` (`p ↦ q`) and `extendedIffAct` (`p ↦ ¬q`) on `projPOp`. -/
theorem extendedAct_projPOp :
    extendedXorAct projPOp = projQOp ∧ extendedIffAct projPOp = negQOp := ⟨binOp_ext, binOp_ext⟩
/-- Iterated `singularActUnary` composes via `singularComp`. -/
theorem singularActUnary_comp (u v g : (Fin 1 → ZMod 2) → ZMod 2) :
    singularActUnary u (singularActUnary v g) = singularActUnary (singularComp u v) g :=
  funext fun x ↦ zmod2_act_comp (g x) (u x) (v x) (x 0)
/-- Iterated `singularActP` and `singularActQ` compose via `singularComp`. -/
theorem singularActBinary_comp (u v : (Fin 1 → ZMod 2) → ZMod 2)
    (g : (Fin 2 → ZMod 2) → ZMod 2) :
    singularActP u (singularActP v g) = singularActP (singularComp u v) g ∧
      singularActQ u (singularActQ v g) = singularActQ (singularComp u v) g :=
  ⟨funext fun x ↦ zmod2_act_comp (g x) (u ![x 0]) (v ![x 0]) (x 0),
   funext fun x ↦ zmod2_act_comp (g x) (u ![x 1]) (v ![x 1]) (x 1)⟩
/-- Commutativity of `singularComp`. -/
theorem singularComp_comm (u v : (Fin 1 → ZMod 2) → ZMod 2) :
    singularComp u v = singularComp v u := by rw [singularComp_def, singularComp_def, add_comm u v]
/-- Associativity and identity (`unaryIdOp`) laws for `singularComp`. -/
theorem singularComp_monoid (u v w : (Fin 1 → ZMod 2) → ZMod 2) :
    singularComp (singularComp u v) w = singularComp u (singularComp v w) ∧
      singularComp unaryIdOp u = u ∧ singularComp u unaryIdOp = u :=
  ⟨by rw [singularComp_def, singularComp_def, singularComp_def, singularComp_def]; abel,
   by rw [singularComp_def, add_comm unaryIdOp u, add_assoc, BooleanRing.add_self, add_zero],
   by rw [singularComp_def, add_assoc, BooleanRing.add_self, add_zero]⟩
/-- Self-inverse law `singularComp u u = unaryIdOp` in the Klein four-group. -/
theorem singularComp_self (u : (Fin 1 → ZMod 2) → ZMod 2) : singularComp u u = unaryIdOp := by
  rw [singularComp_def, BooleanRing.add_self, zero_add]
/-- Row `=` (`unaryIdOp`) of the $4 \times 4$ Klein four-group action table. -/
theorem singularActUnary_row_id :
    singularActUnary unaryIdOp unaryIdOp = unaryIdOp ∧
      singularActUnary unaryIdOp unaryAnnihilOp = unaryAnnihilOp ∧
      singularActUnary unaryIdOp boolNotOp = boolNotOp ∧
      singularActUnary unaryIdOp unaryCreateOp = unaryCreateOp := u4
/-- Row `-` (`unaryAnnihilOp`) of the $4 \times 4$ Klein four-group action table. -/
theorem singularActUnary_row_annihil :
    singularActUnary unaryAnnihilOp unaryIdOp = unaryAnnihilOp ∧
      singularActUnary unaryAnnihilOp unaryAnnihilOp = unaryIdOp ∧
      singularActUnary unaryAnnihilOp boolNotOp = unaryCreateOp ∧
      singularActUnary unaryAnnihilOp unaryCreateOp = boolNotOp := u4
/-- Row `¬` (`boolNotOp`) of the $4 \times 4$ Klein four-group action table. -/
theorem singularActUnary_row_not :
    singularActUnary boolNotOp unaryIdOp = boolNotOp ∧
      singularActUnary boolNotOp unaryAnnihilOp = unaryCreateOp ∧
      singularActUnary boolNotOp boolNotOp = unaryIdOp ∧
      singularActUnary boolNotOp unaryCreateOp = unaryAnnihilOp := u4
/-- Row `+` (`unaryCreateOp`) of the $4 \times 4$ Klein four-group action table. -/
theorem singularActUnary_row_create :
    singularActUnary unaryCreateOp unaryIdOp = unaryCreateOp ∧
      singularActUnary unaryCreateOp unaryAnnihilOp = boolNotOp ∧
      singularActUnary unaryCreateOp boolNotOp = unaryAnnihilOp ∧
      singularActUnary unaryCreateOp unaryCreateOp = unaryIdOp := u4
/-- Commutation and complementation identities `-(¬p) = 1`, `+(¬p) = 0`, and
`+(-p) = -(+p) = ¬p`. -/
theorem singularActUnary_annihil_create_not :
    singularActUnary unaryAnnihilOp boolNotOp = unaryCreateOp ∧
      singularActUnary unaryCreateOp boolNotOp = unaryAnnihilOp ∧
      singularActUnary unaryCreateOp unaryAnnihilOp = boolNotOp ∧
      singularActUnary unaryAnnihilOp unaryCreateOp = boolNotOp := u4
end TranslationActionsAndKleinFourGroup

/-! ### Coordinate Lowering/Lifting, Matrix Stacking, and Creation–Annihilation Identities -/
section CoordinateActionsAndCreationAnnihilation
/-- Lifting action: `unaryCreateOp` adds `1` to the second coordinate of `unaryTruthPair`. -/
theorem unaryTruthPair_singularActUnary_create (g : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryTruthPair (singularActUnary unaryCreateOp g) =
      ((unaryTruthPair g).1, (unaryTruthPair g).2 + 1) := by
  simp [show (1 : ZMod 2) + 1 = 0 by decide]
/-- Lowering action: `unaryAnnihilOp` adds `1` to the first entry of `unaryTruthPair`. -/
theorem unaryTruthPair_singularActUnary_annihil (g : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryTruthPair (singularActUnary unaryAnnihilOp g) =
      ((unaryTruthPair g).1 + 1, (unaryTruthPair g).2) := by simp
/-- Negation action: `boolNotOp` adds `1` to both coordinates of `unaryTruthPair`. -/
theorem unaryTruthPair_singularActUnary_not (g : (Fin 1 → ZMod 2) → ZMod 2) :
    unaryTruthPair (singularActUnary boolNotOp g) =
      ((unaryTruthPair g).1 + 1, (unaryTruthPair g).2 + 1) := by
  simp [show (1 : ZMod 2) + 1 = 0 by decide]
/-- Stacking the truth pair of `unaryCreateOp` over `unaryAnnihilOp` yields `projQOpᵀ`
(`projPOp`). -/
theorem matrix_stack_create_annihil_eq_transpose_projQOp :
    Matrix.of ![![(unaryTruthPair unaryCreateOp).1, (unaryTruthPair unaryCreateOp).2],
      ![(unaryTruthPair unaryAnnihilOp).1, (unaryTruthPair unaryAnnihilOp).2]] =
      (binaryTruthMatrix projQOp).transpose ∧
    Matrix.of ![![(unaryTruthPair unaryCreateOp).1, (unaryTruthPair unaryCreateOp).2],
      ![(unaryTruthPair unaryAnnihilOp).1, (unaryTruthPair unaryAnnihilOp).2]] =
      binaryTruthMatrix projPOp := by
  refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)
/-- Stacking the truth pair of `unaryAnnihilOp` over `unaryCreateOp` yields `negPOp`. -/
theorem matrix_stack_annihil_create_eq_projPOp_add_ones :
    Matrix.of ![![(unaryTruthPair unaryAnnihilOp).1, (unaryTruthPair unaryAnnihilOp).2],
      ![(unaryTruthPair unaryCreateOp).1, (unaryTruthPair unaryCreateOp).2]] =
      binaryTruthMatrix projPOp + Matrix.of ![![1, 1], ![1, 1]] ∧
    Matrix.of ![![(unaryTruthPair unaryAnnihilOp).1, (unaryTruthPair unaryAnnihilOp).2],
      ![(unaryTruthPair unaryCreateOp).1, (unaryTruthPair unaryCreateOp).2]] =
      binaryTruthMatrix negPOp := by
  refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)
/-- Pointwise sum `p_u + p_v` never equals the composed action of `u` and `v` on `unaryIdOp`. -/
theorem singular_value_add_ne_comp_act (u v : (Fin 1 → ZMod 2) → ZMod 2) :
    singularActUnary u unaryIdOp + singularActUnary v unaryIdOp ≠
      singularActUnary u (singularActUnary v unaryIdOp) := by
  intro h; have h1 := congr_fun h ![1]
  simp only [Pi.add_apply, singularActUnary_apply, Matrix.cons_val_zero] at h1
  rcases zmod2_eq_zero_or_one (u ![1]) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (v ![1]) with hv | hv <;>
    simp [hu, hv, show (1 : ZMod 2) + 1 = 0 by decide] at h1
/-- Non-distributivity witness: `p_+ + p_- = p_+` whereas `(+ ∘ -) ∘ p = p_¬`, so `p_+ ≠ p_¬`. -/
theorem singular_value_add_ne_comp_act_create_annihil :
    singularActUnary unaryCreateOp unaryIdOp + singularActUnary unaryAnnihilOp unaryIdOp =
      unaryCreateOp ∧
    singularActUnary unaryCreateOp (singularActUnary unaryAnnihilOp unaryIdOp) = boolNotOp ∧
    singularActUnary unaryCreateOp unaryIdOp + singularActUnary unaryAnnihilOp unaryIdOp ≠
      singularActUnary unaryCreateOp (singularActUnary unaryAnnihilOp unaryIdOp) :=
  ⟨unaryOp_ext, unaryOp_ext, singular_value_add_ne_comp_act _ _⟩
/-- Self-addition of any acted value on `unaryIdOp` vanishes (`p_u + p_u = 0`). -/
theorem singular_value_add_self (u : (Fin 1 → ZMod 2) → ZMod 2) :
    singularActUnary u unaryIdOp + singularActUnary u unaryIdOp = unaryAnnihilOp := by
  rw [BooleanRing.add_self]; exact unaryOp_ext
/-- Creation–annihilation sum `(p_- + p_x) + (p_x + p_+) = 1` (`unaryCreateOp`) for every `u`. -/
theorem annihil_add_add_create (u : (Fin 1 → ZMod 2) → ZMod 2) :
    (unaryAnnihilOp + u) + (u + unaryCreateOp) = unaryCreateOp := by
  rw [show unaryAnnihilOp = 0 from unaryOp_ext, zero_add, ← add_assoc, BooleanRing.add_self,
    zero_add]
/-- Self-cancellation `(p_- + p_+) + (p_+ + p_-) = 0` (`unaryAnnihilOp`) of creation and
annihilation. -/
theorem annihil_add_create_self_cancel :
    (unaryAnnihilOp + unaryCreateOp) + (unaryCreateOp + unaryAnnihilOp) = unaryAnnihilOp := by
  rw [add_comm unaryCreateOp unaryAnnihilOp, BooleanRing.add_self]; exact unaryOp_ext
/-- Refutation of the Theorem 4.6 proof display appending `+ 1` to the creation–annihilation sum. -/
theorem annihil_add_create_self_cancel_add_one_ne_zero :
    (unaryAnnihilOp + unaryCreateOp) + (unaryCreateOp + unaryAnnihilOp) + 1 ≠ unaryAnnihilOp := by
  intro h; have h1 := congr_fun h ![1]; revert h1; decide
/-- Truth-pair creation–annihilation sum `((0, 0) + p) + (p + (1, 1)) = (1, 1)` for every
`p : ZMod 2 × ZMod 2` (Theorem 4.6). -/
theorem truthPair_annihil_add_create (p : ZMod 2 × ZMod 2) :
    (((0 : ZMod 2), (0 : ZMod 2)) + p) + (p + (1, 1)) = (1, 1) := by
  rcases p with ⟨p1, p2⟩; fin_cases p1 <;> fin_cases p2 <;> decide
/-- Truth-pair self-cancellation `((0, 0) + (1, 1)) + ((1, 1) + (0, 0)) = (0, 0)`
(Theorem 4.6). -/
theorem truthPair_annihil_create_self_cancel :
    (((0 : ZMod 2), (0 : ZMod 2)) + (1, 1)) + (((1 : ZMod 2), (1 : ZMod 2)) + (0, 0)) =
      (0, 0) := by
  decide
/-- Counterexample refuting the Theorem 4.6 proof display appending `+(1, 1)` to the truth-pair
self-cancellation sum. -/
theorem truthPair_annihil_create_self_cancel_add_one_ne_zero :
    (((0 : ZMod 2), (0 : ZMod 2)) + (1, 1)) + (((1 : ZMod 2), (1 : ZMod 2)) + (0, 0)) + (1, 1) ≠
      (0, 0) := by
  decide
end CoordinateActionsAndCreationAnnihilation
end Papers.arxiv_2602_11848
