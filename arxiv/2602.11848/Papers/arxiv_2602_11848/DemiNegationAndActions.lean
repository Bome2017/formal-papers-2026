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
public import Papers.arxiv_2602_11848.SingularOperators

/-!
# Demi-Negation, Triad Cycle, and Singular Actions on Binary Operators (`arXiv:2602.11848v1`, §4)

Formalizes the second half of Section 4 of Pelle Brooke Borgeke, *PBNF-transform as a formulation
of Propositional Calculus, II* (`arXiv:2602.11848v1`, Theorem 4.7 through Remark 4.13,
`document.tex`, lines 250–334):
- non-existence of a normal-space square root of negation (`Theorem 4.7`), complement-space
  involution decomposition, and extended `|`/`⇔` negation identities;
- Belnap–Dunn 4-valued cyclic demi-negation `demiNegFour`, its $\mathbb{Z}/4\mathbb{Z}$ action,
  and explicit refutations of the `ZMod 4` remark claims (`Remark 4.8`);
- the 6-step negacyclic PBNF triad polynomial iteration `pbnfTriadEval` (`Proposition 4.9`);
- lowering De Morgan identities (`Lemma 4.10`) and counterexamples refuting the swapped
  definitions (`Definition 4.11`);
- the complete $4 \times 16$ singular translation action table on binary Boolean operators
  (`Theorem 4.12` and `Remark 4.13`), together with counterexamples for all `13` typographical
  table discrepancies.
-/

public section

namespace Papers.arxiv_2602_11848

open BooleanFunction

section Helpers

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma fin_two_vec_eta (x : Fin 2 → ZMod 2) : x = ![x 0, x 1] := by
  ext i; fin_cases i <;> rfl

private lemma binaryBoolOp_ext {f g : (Fin 2 → ZMod 2) → ZMod 2}
    (h11 : f ![1, 1] = g ![1, 1]) (h10 : f ![1, 0] = g ![1, 0])
    (h01 : f ![0, 1] = g ![0, 1]) (h00 : f ![0, 0] = g ![0, 0]) : f = g := by
  ext x; rw [fin_two_vec_eta x]
  rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with hx1 | hx1 <;>
    simp only [hx0, hx1, h11, h10, h01, h00]

private lemma binOp_ext {f g : (Fin 2 → ZMod 2) → ZMod 2}
    (h : f ![1, 1] = g ![1, 1] ∧ f ![1, 0] = g ![1, 0] ∧
      f ![0, 1] = g ![0, 1] ∧ f ![0, 0] = g ![0, 0] := by decide) : f = g :=
  binaryBoolOp_ext h.1 h.2.1 h.2.2.1 h.2.2.2

private lemma b4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : (Fin 2 → ZMod 2) → ZMod 2}
    (h1 : a₁ = b₁ := by exact binOp_ext) (h2 : a₂ = b₂ := by exact binOp_ext)
    (h3 : a₃ = b₃ := by exact binOp_ext) (h4 : a₄ = b₄ := by exact binOp_ext) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := ⟨h1, h2, h3, h4⟩

private lemma binOp_ne {f g : (Fin 2 → ZMod 2) → ZMod 2} (x : Fin 2 → ZMod 2)
    (hx : f x ≠ g x := by decide) : f ≠ g := fun h ↦ hx (congr_fun h x)

end Helpers

/-! ### Negation Decomposition, 4-Valued Demi-Negation, and 6-Step PBNF Triad Cycle -/

section DemiNegationAndTriadCycle

/-- No unary Boolean operator `u` satisfies `u ![u x] = boolNotOp x` for all `x`. -/
theorem not_exists_unaryBoolOp_sq_boolNotOp :
    ¬ ∃ u : (Fin 1 → ZMod 2) → ZMod 2, ∀ x : Fin 1 → ZMod 2, u ![u x] = boolNotOp x :=
  fun ⟨u, hu⟩ ↦ not_exists_unary_sq_root_neg ⟨fun z ↦ u ![z], fun z ↦ hu ![z]⟩

/-- No singular operator `u` satisfies `(singularActUnary u)^[2] = singularActUnary boolNotOp`. -/
theorem not_exists_singularActUnary_sq_boolNotOp :
    ¬ ∃ u : (Fin 1 → ZMod 2) → ZMod 2, ∀ g : (Fin 1 → ZMod 2) → ZMod 2,
      singularActUnary u (singularActUnary u g) = singularActUnary boolNotOp g := by
  rintro ⟨u, hu⟩; have hid := hu unaryIdOp
  rw [singularActUnary_involutive u unaryIdOp, singularActUnary_on_unaryIdOp] at hid
  have h0 := congr_fun hid ![0]; revert h0; decide

/-- In the complement unary PBNF space, `boolNotOp` maps to `unaryPolyP`, and `unaryAnnihilOp`
gives a nontrivial involution `-(-p) = p` on `unaryIdOp`. -/
theorem complement_space_annihil_decomposition :
    unaryPbnfCompl boolNotOp = unaryPolyP ∧
      singularActUnary unaryAnnihilOp (singularActUnary unaryAnnihilOp unaryIdOp) = unaryIdOp ∧
      singularActUnary unaryAnnihilOp unaryIdOp ≠ unaryIdOp :=
  ⟨unaryPbnfCompl_boolNotOp, singularActUnary_involutive _ _,
   fun h ↦ by have h1 := congr_fun h ![1]; revert h1; decide⟩

/-- For `extendedXorAct` (`|`), applying `f` to `f g + 1` equals `g + 1`. -/
theorem extendedXorAct_add_one (g : (Fin 2 → ZMod 2) → ZMod 2) :
    extendedXorAct (extendedXorAct g + 1) = g + 1 := by
  rw [extendedXorAct_def, extendedXorAct_def, add_right_comm g boolXorOp 1,
    add_assoc (g + 1) boolXorOp boolXorOp, BooleanRing.add_self, add_zero]

/-- Composing `extendedIffAct` with `extendedXorAct` yields output negation `¬g`, and
`extendedIffAct` satisfies `I(I g + 1) = g + 1`. -/
theorem extendedIffAct_extendedXorAct (g : (Fin 2 → ZMod 2) → ZMod 2) :
    extendedIffAct (extendedXorAct g) = singularActP boolNotOp g ∧
      extendedIffAct (extendedIffAct g + 1) = g + 1 := by
  refine ⟨?_, by rw [extendedIffAct_def, extendedIffAct_def, add_right_comm g boolIffOp 1,
    add_assoc (g + 1) boolIffOp boolIffOp, BooleanRing.add_self, add_zero]⟩
  ext x; simp only [extendedIffAct_apply, extendedXorAct_apply, singularActP_apply, boolNotOp_apply,
    Matrix.cons_val_zero]
  have h1 : (x 0 + x 1) + (x 0 + x 1 + 1) = 1 := by
    rw [← add_assoc, BooleanRing.add_self, zero_add]
  have h2 : x 0 + 1 + x 0 = 1 := by rw [add_right_comm, BooleanRing.add_self, zero_add]
  rw [add_assoc, h1, h2]

/-- Belnap–Dunn 4-valued cyclic demi-negation `v ↦ ![v 1, v 0 + 1]`. -/
@[expose] def demiNegFour (v : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 := ![v 1, v 0 + 1]
lemma demiNegFour_def (v : Fin 2 → ZMod 2) : demiNegFour v = ![v 1, v 0 + 1] := rfl
@[simp, grind =] lemma demiNegFour_zero (v : Fin 2 → ZMod 2) : demiNegFour v 0 = v 1 := rfl
@[simp, grind =] lemma demiNegFour_one (v : Fin 2 → ZMod 2) : demiNegFour v 1 = v 0 + 1 := rfl

/-- `demiNegFour` equals `(negacyclicShiftEquiv 1).symm`, inverse to `negacyclicShift 1`. -/
theorem demiNegFour_eq_negacyclicShiftEquiv_symm (v : Fin 2 → ZMod 2) :
    demiNegFour v = (negacyclicShiftEquiv 1).symm v := by
  apply (negacyclicShiftEquiv 1).injective
  rw [Equiv.apply_symm_apply, negacyclicShiftEquiv_apply, funext_iff, Fin.forall_fin_two]
  exact ⟨by simp [add_one_add_one],
    by rw [show (1 : Fin 2) = Fin.succ 0 from rfl, negacyclicShift_succ, Fin.castSucc_zero,
      demiNegFour_zero]; rfl⟩

/-- Four-step orbit `(1, 0) ↦ (0, 0) ↦ (0, 1) ↦ (1, 1) ↦ (1, 0)` of `demiNegFour`. -/
theorem demiNegFour_orbit_one_zero :
    (demiNegFour)^[1] ![(1 : ZMod 2), 0] = ![0, 0] ∧
      (demiNegFour)^[2] ![(1 : ZMod 2), 0] = ![0, 1] ∧
      (demiNegFour)^[3] ![(1 : ZMod 2), 0] = ![1, 1] ∧
      (demiNegFour)^[4] ![(1 : ZMod 2), 0] = ![1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> decide)

/-- `(demiNegFour)^[2] v = v + 1`, and element `2` is its own inverse. -/
theorem iterate_two_demiNegFour (v : Fin 2 → ZMod 2) :
    (demiNegFour)^[2] v = v + 1 ∧ ((demiNegFour)^[2])^[2] v = v :=
  ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp [add_one_add_one]⟩

/-- Four steps act as identity (`(demiNegFour)^[4] v = v`). -/
theorem iterate_four_demiNegFour (v : Fin 2 → ZMod 2) : (demiNegFour)^[4] v = v := by
  ext i; fin_cases i <;> simp [add_one_add_one]

/-- Generator `3` (`(demiNegFour)^[3]`) also squares to negation `v ↦ v + 1`. -/
theorem iterate_two_iterate_three_demiNegFour (v : Fin 2 → ZMod 2) :
    ((demiNegFour)^[3])^[2] v = v + 1 := by ext i; fin_cases i <;> simp [add_one_add_one]

private lemma iterate_four_mul_demiNegFour : ∀ (k : ℕ) (v : Fin 2 → ZMod 2),
    (demiNegFour)^[4 * k] v = v
  | 0, _ => rfl
  | k + 1, v => by
    rw [Nat.mul_succ, Function.iterate_add_apply, iterate_four_demiNegFour,
      iterate_four_mul_demiNegFour k]

/-- Iterating `demiNegFour` respects addition in `ZMod 4`. -/
theorem iterate_zmod4_add_demiNegFour (a b : ZMod 4) (v : Fin 2 → ZMod 2) :
    (demiNegFour)^[(a + b).val] v = (demiNegFour)^[a.val] ((demiNegFour)^[b.val] v) := by
  rw [ZMod.val_add, ← Function.iterate_add_apply]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 4, add_comm, Function.iterate_add_apply]
  rw [iterate_four_mul_demiNegFour]

/-- In `ZMod 4`, `2 + 2 = 0 ≠ 2`, refuting the claim that `2` squares to `2`. -/
theorem two_add_two_ne_two_zmod4 : (2 : ZMod 4) + 2 ≠ 2 := by decide

/-- Squaring `(demiNegFour)^[2]` on `![1, 0]` yields `![1, 0]`, not negation `![0, 1]`. -/
theorem iterate_two_sq_demiNegFour_ne_neg :
    ((demiNegFour)^[2])^[2] ![(1 : ZMod 2), 0] ≠ ![0, 1] := by decide

/-- Composing `(demiNegFour)^[1]` after `(demiNegFour)^[2]` (`-(¬p)`) on `![1, 0]` yields
`![1, 1]` (`+p`), matching Remark 4.8's first display. -/
theorem demiNegFour_annihil_not_eq_create :
    (demiNegFour)^[1] ((demiNegFour)^[2] ![(1 : ZMod 2), 0]) = ![1, 1] := by decide

/-- Composing `(demiNegFour)^[3]` after `(demiNegFour)^[2]` (`+(¬p)`) on `![1, 0]` yields
`![0, 0]` (`-p`), not `![1, 1]` (`+p`), refuting Remark 4.8's second display. -/
theorem demiNegFour_create_not_eq_annihil :
    (demiNegFour)^[3] ((demiNegFour)^[2] ![(1 : ZMod 2), 0]) = ![0, 0] ∧
      (demiNegFour)^[3] ((demiNegFour)^[2] ![(1 : ZMod 2), 0]) ≠ ![1, 1] := ⟨by decide, by decide⟩

/-- Triad-indexed binary PBNF polynomial `g(p + s₀, q + s₁, 1 + s₂)` for `s : Fin 3 → ZMod 2`. -/
@[expose] noncomputable def pbnfTriadEval (s : Fin 3 → ZMod 2)
    (f : (Fin 2 → ZMod 2) → ZMod 2) : MvPolynomial (Fin 2) (ZMod 2) :=
  anfPoly (fun x ↦ f ![x 0 + s 0, x 1 + s 1] + s 2)
lemma pbnfTriadEval_def (s : Fin 3 → ZMod 2) (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfTriadEval s f = anfPoly (fun x ↦ f ![x 0 + s 0, x 1 + s 1] + s 2) := rfl
@[simp, grind =] theorem eval_pbnfTriadEval (s : Fin 3 → ZMod 2)
    (f : (Fin 2 → ZMod 2) → ZMod 2) (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x (pbnfTriadEval s f) = f ![x 0 + s 0, x 1 + s 1] + s 2 := eval_anfPoly _ x

private lemma eq_triad {s : Fin 3 → ZMod 2} {f : (Fin 2 → ZMod 2) → ZMod 2}
    {P : MvPolynomial (Fin 2) (ZMod 2)} (hml : IsMultilinearPoly P)
    (hev : ∀ x : Fin 2 → ZMod 2, f ![x 0 + s 0, x 1 + s 1] + s 2 = MvPolynomial.eval x P) :
    pbnfTriadEval s f = P :=
  eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _) hml fun x ↦
    (eval_pbnfTriadEval s f x).trans (hev x)

/-- At shift `![0, 0, 0]`, `pbnfTriadEval` equals `pbnfNormal f`. -/
@[simp, grind =] theorem pbnfTriadEval_zero_zero_zero (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfTriadEval ![0, 0, 0] f = pbnfNormal f :=
  eq_triad (isMultilinearPoly_pbnfNormal f) fun x ↦ by simp [← fin_two_vec_eta x]

/-- At shift `![0, 0, 1]`, `pbnfTriadEval` equals `pbnfCompl f`. -/
@[simp, grind =] theorem pbnfTriadEval_zero_zero_one (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfTriadEval ![0, 0, 1] f = pbnfCompl f :=
  eq_triad (isMultilinearPoly_pbnfCompl f) fun x ↦ by simp [← fin_two_vec_eta x]

/-- At shift `![1, 1, 0]`, `pbnfTriadEval` equals `pbnfPullback f`. -/
@[simp, grind =] theorem pbnfTriadEval_one_one_zero (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfTriadEval ![1, 1, 0] f = pbnfPullback f :=
  eq_triad (isMultilinearPoly_pbnfPullback f) fun x ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero,
      eval_pbnfPullback]; congr 1; ext i; fin_cases i <;> rfl

/-- At shift `![1, 1, 1]`, `pbnfTriadEval` equals `pbnfPullbackCompl f`. -/
@[simp, grind =] theorem pbnfTriadEval_one_one_one (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfTriadEval ![1, 1, 1] f = pbnfPullbackCompl f :=
  eq_triad (isMultilinearPoly_pbnfPullbackCompl f) fun x ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, eval_pbnfPullbackCompl]
    congr 2; ext i; fin_cases i <;> rfl

/-- Two steps of `negacyclicShift 2` from `0` map `pbnfTriadEval` to `pbnfPullback f`. -/
theorem pbnfTriadEval_iterate_two (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfTriadEval ((negacyclicShift 2)^[2] 0) f = pbnfPullback f := by
  rw [iterate_two_negacyclicShift_two_zero, pbnfTriadEval_one_one_zero]

/-- Three steps of `negacyclicShift 2` from `0` map `pbnfTriadEval` to `pbnfPullbackCompl f`. -/
theorem pbnfTriadEval_iterate_three (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfTriadEval ((negacyclicShift 2)^[3] 0) f = pbnfPullbackCompl f := by
  rw [iterate_three_negacyclicShift_two_zero, pbnfTriadEval_one_one_one]

/-- Five and six steps of `negacyclicShift 2` from `0` yield `pbnfCompl f` and `pbnfNormal f`. -/
theorem pbnfTriadEval_iterate_five_and_six (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfTriadEval ((negacyclicShift 2)^[5] 0) f = pbnfCompl f ∧
      pbnfTriadEval ((negacyclicShift 2)^[6] 0) f = pbnfNormal f :=
  ⟨by rw [iterate_five_negacyclicShift_two_zero, pbnfTriadEval_zero_zero_one],
   by rw [iterate_six_negacyclicShift_two_zero, pbnfTriadEval_zero_zero_zero]⟩

/-- One and four steps of `negacyclicShift 2` from `0` yield the intermediate partial-pullback
polynomials `g(p', q, 1)` and `g(p, q', 1')`. -/
theorem pbnfTriadEval_iterate_one_and_four (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfTriadEval ((negacyclicShift 2)^[1] 0) f = anfPoly (fun x ↦ f ![x 0 + 1, x 1]) ∧
      pbnfTriadEval ((negacyclicShift 2)^[4] 0) f = anfPoly (fun x ↦ f ![x 0, x 1 + 1] + 1) :=
  ⟨by rw [iterate_one_negacyclicShift_two_zero, pbnfTriadEval_def]; congr 1; ext x; simp,
   by rw [iterate_four_negacyclicShift_two_zero, pbnfTriadEval_def]; congr 1; ext x; simp⟩

/-- Four steps of `negacyclicShift 2` from `0` do not equal `pbnfPullbackCompl boolAndOp`
(which occurs at step `3`, matching the three `g'` applications in Proposition 4.9). -/
theorem pbnfTriadEval_iterate_four_ne_pullbackCompl :
    pbnfTriadEval ((negacyclicShift 2)^[4] 0) boolAndOp ≠ pbnfPullbackCompl boolAndOp := by
  intro h
  have hev := congrArg (MvPolynomial.eval ![1, 0]) h
  rw [eval_pbnfTriadEval, eval_pbnfPullbackCompl, iterate_four_negacyclicShift_two_zero] at hev
  revert hev; decide

end DemiNegationAndTriadCycle

/-! ### Lowering De Morgan Laws and Complete $4 \times 16$ Singular Action on Binary Operators -/

section SingularActionOnBinaryOperators

/-- Lowering action on disjunction: `-(p ∨ q) = p ⇍ q` (`boolConvNimpOp`). -/
theorem singularActP_annihil_boolOrOp : singularActP unaryAnnihilOp boolOrOp = boolConvNimpOp :=
  binOp_ext

/-- Lowering action on conjunction: `-(p ∧ q) = p ⇏ q` (`boolNimpOp`). -/
theorem singularActP_annihil_boolAndOp : singularActP unaryAnnihilOp boolAndOp = boolNimpOp :=
  binOp_ext

/-- Conjunction and negated-conditional forms of `-(p ∨ q)` and `-(p ∧ q)`. -/
theorem singularActP_annihil_deMorgan_forms :
    singularActP unaryAnnihilOp boolOrOp = (fun x ↦ boolAndOp ![x 0 + 1, x 1]) ∧
      singularActP unaryAnnihilOp boolOrOp = boolOutputCompl boolConvImpOp ∧
      singularActP unaryAnnihilOp boolAndOp = (fun x ↦ boolAndOp ![x 0, x 1 + 1]) ∧
      singularActP unaryAnnihilOp boolAndOp = boolOutputCompl boolImpOp :=
  ⟨binOp_ext, binOp_ext, binOp_ext, binOp_ext⟩

/-- Lowering De Morgan identities `-(p ∨ q) = ¬(p ∨ ¬q)` and `-(p ∧ q) = ¬(¬p ∨ q)`. -/
theorem singularActP_annihil_deMorgan_repaired :
    singularActP unaryAnnihilOp boolOrOp =
        (fun x ↦ boolNotOp ![boolOrOp ![x 0, boolNotOp ![x 1]]]) ∧
      singularActP unaryAnnihilOp boolAndOp =
        (fun x ↦ boolNotOp ![boolOrOp ![boolNotOp ![x 0], x 1]]) := ⟨binOp_ext, binOp_ext⟩

/-- Counterexample at `![1, 0]` showing `-(p ∨ q)` differs from `boolNimpOp`. -/
theorem singularActP_annihil_boolOrOp_ne_nimp_at_one_zero :
    singularActP unaryAnnihilOp boolOrOp ![1, 0] ≠ boolNimpOp ![1, 0] := by decide

/-- Counterexample at `![1, 0]` showing `-(p ∧ q)` differs from `boolConvNimpOp`. -/
theorem singularActP_annihil_boolAndOp_ne_convNimp_at_one_zero :
    singularActP unaryAnnihilOp boolAndOp ![1, 0] ≠ boolConvNimpOp ![1, 0] := by decide

/-- Function inequality refuting Definition 4.11(i): `-(p ∨ q) ≠ ¬(¬p ∨ q)`. -/
theorem singularActP_annihil_boolOrOp_ne_not_or_not_left :
    singularActP unaryAnnihilOp boolOrOp ≠
      (fun x ↦ boolNotOp ![boolOrOp ![boolNotOp ![x 0], x 1]]) :=
  binOp_ne ![1, 0]

/-- Function inequality refuting Definition 4.11(ii): `-(p ∧ q) ≠ ¬(p ∨ ¬q)`. -/
theorem singularActP_annihil_boolAndOp_ne_not_or_not_right :
    singularActP unaryAnnihilOp boolAndOp ≠
      (fun x ↦ boolNotOp ![boolOrOp ![x 0, boolNotOp ![x 1]]]) :=
  binOp_ne ![1, 0]

/-- Singular action column on `p ∧ q` (`boolAndOp`) under `singularActP`. -/
theorem singularActP_col_boolAndOp :
    singularActP unaryIdOp boolAndOp = boolAndOp ∧
      singularActP unaryAnnihilOp boolAndOp = boolNimpOp ∧
      singularActP boolNotOp boolAndOp = boolNandOp ∧
      singularActP unaryCreateOp boolAndOp = boolImpOp := b4

/-- Singular action column on `p ∨ q` (`boolOrOp`) under `singularActP`. -/
theorem singularActP_col_boolOrOp :
    singularActP unaryIdOp boolOrOp = boolOrOp ∧
      singularActP unaryAnnihilOp boolOrOp = boolConvNimpOp ∧
      singularActP boolNotOp boolOrOp = boolNorOp ∧
      singularActP unaryCreateOp boolOrOp = boolConvImpOp := b4

/-- Singular action column on `p ⇒ q` (`boolImpOp`) under `singularActP`. -/
theorem singularActP_col_boolImpOp :
    singularActP unaryIdOp boolImpOp = boolImpOp ∧
      singularActP unaryAnnihilOp boolImpOp = boolNandOp ∧
      singularActP boolNotOp boolImpOp = boolNimpOp ∧
      singularActP unaryCreateOp boolImpOp = boolAndOp := b4

/-- Singular action column on `p ⇐ q` (`boolConvImpOp`) under `singularActP`. -/
theorem singularActP_col_boolConvImpOp :
    singularActP unaryIdOp boolConvImpOp = boolConvImpOp ∧
      singularActP unaryAnnihilOp boolConvImpOp = boolNorOp ∧
      singularActP boolNotOp boolConvImpOp = boolConvNimpOp ∧
      singularActP unaryCreateOp boolConvImpOp = boolOrOp := b4

/-- Singular action column on `p ⇔ q` (`boolIffOp`) under `singularActP`. -/
theorem singularActP_col_boolIffOp :
    singularActP unaryIdOp boolIffOp = boolIffOp ∧
      singularActP unaryAnnihilOp boolIffOp = negQOp ∧
      singularActP boolNotOp boolIffOp = boolXorOp ∧
      singularActP unaryCreateOp boolIffOp = projQOp := b4

/-- Second-coordinate counterpart `singularActQ unaryAnnihilOp boolIffOp = negPOp` (`¬p / ¬q`). -/
theorem singularActQ_annihil_boolIffOp : singularActQ unaryAnnihilOp boolIffOp = negPOp := binOp_ext

/-- Second-coordinate counterpart `singularActQ unaryCreateOp boolIffOp = projPOp`. -/
theorem singularActQ_create_boolIffOp : singularActQ unaryCreateOp boolIffOp = projPOp := binOp_ext

/-- Singular action column on `¬p` (`negPOp`) under `singularActP`. -/
theorem singularActP_col_negPOp :
    singularActP unaryIdOp negPOp = negPOp ∧ singularActP unaryAnnihilOp negPOp = tautOp ∧
      singularActP boolNotOp negPOp = projPOp ∧ singularActP unaryCreateOp negPOp = contraOp := b4

/-- Singular action column on `¬q` (`negQOp`) under `singularActQ`. -/
theorem singularActQ_col_negQOp :
    singularActQ unaryIdOp negQOp = negQOp ∧ singularActQ unaryAnnihilOp negQOp = tautOp ∧
      singularActQ boolNotOp negQOp = projQOp ∧ singularActQ unaryCreateOp negQOp = contraOp := b4

/-- Singular action column on `p ↓ q` (`boolNorOp`) under `singularActP`. -/
theorem singularActP_col_boolNorOp :
    singularActP unaryIdOp boolNorOp = boolNorOp ∧
      singularActP unaryAnnihilOp boolNorOp = boolConvImpOp ∧
      singularActP boolNotOp boolNorOp = boolOrOp ∧
      singularActP unaryCreateOp boolNorOp = boolConvNimpOp := b4

/-- Singular action column on `p ↑ q` (`boolNandOp`) under `singularActP`. -/
theorem singularActP_col_boolNandOp :
    singularActP unaryIdOp boolNandOp = boolNandOp ∧
      singularActP unaryAnnihilOp boolNandOp = boolImpOp ∧
      singularActP boolNotOp boolNandOp = boolAndOp ∧
      singularActP unaryCreateOp boolNandOp = boolNimpOp := b4

/-- Singular action column on `p | q` (`boolXorOp`) under `singularActP`. -/
theorem singularActP_col_boolXorOp :
    singularActP unaryIdOp boolXorOp = boolXorOp ∧
      singularActP unaryAnnihilOp boolXorOp = projQOp ∧
      singularActP boolNotOp boolXorOp = boolIffOp ∧
      singularActP unaryCreateOp boolXorOp = negQOp := b4

/-- Singular action column on `p ⇏ q` (`boolNimpOp`) under `singularActP`. -/
theorem singularActP_col_boolNimpOp :
    singularActP unaryIdOp boolNimpOp = boolNimpOp ∧
      singularActP unaryAnnihilOp boolNimpOp = boolAndOp ∧
      singularActP boolNotOp boolNimpOp = boolImpOp ∧
      singularActP unaryCreateOp boolNimpOp = boolNandOp := b4

/-- Singular action column on `p ⇍ q` (`boolConvNimpOp`) under `singularActP`. -/
theorem singularActP_col_boolConvNimpOp :
    singularActP unaryIdOp boolConvNimpOp = boolConvNimpOp ∧
      singularActP unaryAnnihilOp boolConvNimpOp = boolOrOp ∧
      singularActP boolNotOp boolConvNimpOp = boolConvImpOp ∧
      singularActP unaryCreateOp boolConvNimpOp = boolNorOp := b4

/-- Singular action column on `p` (`projPOp`) under `singularActP`. -/
theorem singularActP_col_projPOp :
    singularActP unaryIdOp projPOp = projPOp ∧ singularActP unaryAnnihilOp projPOp = contraOp ∧
      singularActP boolNotOp projPOp = negPOp ∧ singularActP unaryCreateOp projPOp = tautOp := b4

/-- Singular action column on `q` (`projQOp`) under `singularActQ`. -/
theorem singularActQ_col_projQOp :
    singularActQ unaryIdOp projQOp = projQOp ∧ singularActQ unaryAnnihilOp projQOp = contraOp ∧
      singularActQ boolNotOp projQOp = negQOp ∧ singularActQ unaryCreateOp projQOp = tautOp := b4

/-- Singular action column on `1` (`tautOp`) under `singularActP`. -/
theorem singularActP_col_tautOp :
    singularActP unaryIdOp tautOp = tautOp ∧ singularActP unaryAnnihilOp tautOp = negPOp ∧
      singularActP boolNotOp tautOp = contraOp ∧ singularActP unaryCreateOp tautOp = projPOp := b4

/-- Singular action column on `0` (`contraOp`) under `singularActP`. -/
theorem singularActP_col_contraOp :
    singularActP unaryIdOp contraOp = contraOp ∧ singularActP unaryAnnihilOp contraOp = projPOp ∧
      singularActP boolNotOp contraOp = tautOp ∧ singularActP unaryCreateOp contraOp = negPOp := b4

/-- Counterexamples for the `=` row discrepancies `=(p ⇒ q)` and `=(p ⇐ q)` under `singularActP`. -/
theorem singularActP_table_ne_id_row :
    singularActP unaryIdOp boolImpOp ≠ boolAndOp ∧
      singularActP unaryIdOp boolConvImpOp ≠ boolAndOp := ⟨binOp_ne ![0, 0], binOp_ne ![0, 0]⟩

/-- Counterexamples for the `-` row discrepancies `-(p ∨ q)`, `-(p ⇒ q)`, `-(p ⇐ q)`, `-(0)`. -/
theorem singularActP_table_ne_annihil_row :
    singularActP unaryAnnihilOp boolOrOp ≠ boolOrOp ∧
      singularActP unaryAnnihilOp boolImpOp ≠ tautOp ∧
      singularActP unaryAnnihilOp boolConvImpOp ≠ boolConvImpOp ∧
      singularActP unaryAnnihilOp contraOp ≠ contraOp :=
  ⟨binOp_ne ![1, 0], binOp_ne ![1, 1], binOp_ne ![1, 0], binOp_ne ![1, 0]⟩

/-- Counterexamples for the `¬` row discrepancies `¬(p ∨ q)`, `¬(p ⇒ q)`, `¬(p ⇐ q)`, `¬(p ↑ q)`. -/
theorem singularActP_table_ne_not_row :
    singularActP boolNotOp boolOrOp ≠ tautOp ∧ singularActP boolNotOp boolImpOp ≠ boolImpOp ∧
      singularActP boolNotOp boolConvImpOp ≠ boolImpOp ∧
      singularActP boolNotOp boolNandOp ≠ boolImpOp :=
  ⟨binOp_ne ![1, 1], binOp_ne ![1, 1], binOp_ne ![0, 0], binOp_ne ![0, 0]⟩

/-- Counterexamples for the `+` row discrepancies `+(p ⇔ q)`, `+(p ↑ q)`, `+(0)`. -/
theorem singularActP_table_ne_create_row :
    singularActP unaryCreateOp boolIffOp ≠ boolAndOp ∧
      singularActP unaryCreateOp boolNandOp ≠ boolConvImpOp ∧
      singularActP unaryCreateOp contraOp ≠ tautOp :=
  ⟨binOp_ne ![0, 1], binOp_ne ![1, 1], binOp_ne ![1, 0]⟩

/-- Counterexamples showing `-(p ⇐ q)`, `+(p ⇔ q)`, `+(p ↑ q)` also differ under `singularActQ`. -/
theorem singularActQ_table_ne_mixed_cols :
    singularActQ unaryAnnihilOp boolConvImpOp ≠ boolConvImpOp ∧
      singularActQ unaryCreateOp boolIffOp ≠ boolAndOp ∧
      singularActQ unaryCreateOp boolNandOp ≠ boolConvImpOp :=
  ⟨binOp_ne ![1, 1], binOp_ne ![1, 0], binOp_ne ![1, 1]⟩

end SingularActionOnBinaryOperators

end Papers.arxiv_2602_11848
