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
public import Papers.arxiv_2602_11848.Defs

/-!
# Binary PBNF Transform Families and Truth-Matrix Representations (`arXiv:2602.11848v1`, §§1–2)

Formalizes Sections 1 and 2 of Pelle Brooke Borgeke, *PBNF-transform as a formulation of
Propositional Calculus, II* (`arXiv:2602.11848v1`): the 16-operator enumeration over `ZMod 2`
(`card_binaryBoolOps`), Boolean polynomial ring $\mathcal{B}_2$ identities
(`two_mul_boolPoly_eq_zero`, `sub_one_eq_add_one_boolPoly`, `neg_eq_self_boolPoly`),
truth-vector and $2 \times 2$ truth-matrix equivalences and symmetries, multilinear polynomial
bijections for the four Polynomial Boolean Normal Form (PBNF) transform families $\mathcal{H}^*$,
$\mathcal{H}'$, $\mathcal{H}''$, and $\mathcal{H}^{**}$, unique quadratic normal forms,
normal-family evaluations for all 16 operators, Boolean algebra laws (Lemma 2.1), and
connective elimination identities (Example 2.2).
-/

public section

namespace Papers.arxiv_2602_11848

open BooleanFunction

/-! ### 16-Operator Enumeration -/

section BinaryOperators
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
private lemma op_ext {f g : (Fin 2 → ZMod 2) → ZMod 2}
    (h : f ![1, 1] = g ![1, 1] ∧ f ![1, 0] = g ![1, 0] ∧
      f ![0, 1] = g ![0, 1] ∧ f ![0, 0] = g ![0, 0] := by decide) : f = g :=
  binaryBoolOp_ext h.1 h.2.1 h.2.2.1 h.2.2.2

/-- There are `16` binary Boolean operators `(Fin 2 → ZMod 2) → ZMod 2`. -/
theorem card_binaryBoolOps : Fintype.card ((Fin 2 → ZMod 2) → ZMod 2) = 16 := by simp

/-- Enumeration of `Finset.univ` on `(Fin 2 → ZMod 2) → ZMod 2` by the `16` binary operators. -/
theorem univ_binaryBoolOps_eq :
    (Finset.univ : Finset ((Fin 2 → ZMod 2) → ZMod 2)) =
      {contraOp, tautOp, projPOp, negPOp, projQOp, negQOp, boolAndOp, boolOrOp, boolImpOp,
       boolConvImpOp, boolNimpOp, boolConvNimpOp, boolIffOp, boolXorOp, boolNandOp, boolNorOp} := by
  ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have h (g : (Fin 2 → ZMod 2) → ZMod 2) {a b c d : ZMod 2}
      (h1 : f ![1, 1] = a) (h2 : f ![1, 0] = b) (h3 : f ![0, 1] = c) (h4 : f ![0, 0] = d)
      (hg : g ![1, 1] = a ∧ g ![1, 0] = b ∧ g ![0, 1] = c ∧ g ![0, 0] = d := by decide) : f = g :=
    binaryBoolOp_ext (h1.trans hg.1.symm) (h2.trans hg.2.1.symm)
      (h3.trans hg.2.2.1.symm) (h4.trans hg.2.2.2.symm)
  rcases zmod2_eq_zero_or_one (f ![1, 1]) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (f ![1, 0]) with h2 | h2
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      [simp [h contraOp h1 h2 h3 h4]; simp [h boolNorOp h1 h2 h3 h4];
       simp [h boolConvNimpOp h1 h2 h3 h4]; simp [h negPOp h1 h2 h3 h4]]
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      [simp [h boolNimpOp h1 h2 h3 h4]; simp [h negQOp h1 h2 h3 h4];
       simp [h boolXorOp h1 h2 h3 h4]; simp [h boolNandOp h1 h2 h3 h4]]
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      [simp [h boolAndOp h1 h2 h3 h4]; simp [h boolIffOp h1 h2 h3 h4];
       simp [h projQOp h1 h2 h3 h4]; simp [h boolImpOp h1 h2 h3 h4]]
  · rcases zmod2_eq_zero_or_one (f ![0, 1]) with h3 | h3 <;>
      rcases zmod2_eq_zero_or_one (f ![0, 0]) with h4 | h4 <;>
      [simp [h projPOp h1 h2 h3 h4]; simp [h boolConvImpOp h1 h2 h3 h4];
       simp [h boolOrOp h1 h2 h3 h4]; simp [h tautOp h1 h2 h3 h4]]
end BinaryOperators

/-! ### Boolean Polynomial Ring Identities -/
section BooleanPolynomialRing
/-- Collapsing square `(g₁ + g₂) ^ 2 = g₁ + g₂` in $\mathcal{B}_2$. -/
theorem add_sq_boolPoly (g₁ g₂ : CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))) :
    (g₁ + g₂) ^ 2 = g₁ + g₂ := pow_eq_self_of_pos (by omega)
/-- Annihilation `2 * g₁ * g₂ = 0` in $\mathcal{B}_2$. -/
theorem two_mul_boolPoly_eq_zero
    (g₁ g₂ : CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))) :
    2 * g₁ * g₂ = 0 := by rw [two_mul, add_mul, BooleanRing.add_self]
/-- Subtracting `1` coincides with adding `1` in $\mathcal{B}_2$. -/
theorem sub_one_eq_add_one_boolPoly
    (g : CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))) :
    g - 1 = g + 1 := by rw [sub_eq_add_neg, BooleanRing.neg_eq]
/-- Additive negation fixes every element `-g = g` in $\mathcal{B}_2$. -/
theorem neg_eq_self_boolPoly (g : CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))) :
    -g = g := BooleanRing.neg_eq g
/-- $2 \times 2$ Boolean polynomial matrix product generating `p(q + 1)`, `0`, `p + q`, `pq + 1`. -/
theorem boolPoly_matrix_mul_example :
    Matrix.of ![![boolPolyP, boolPolyP], ![boolPolyQ, 1]] *
      Matrix.of ![![boolPolyQ, boolPolyP], ![boolPolyP, 1]] =
    Matrix.of ![![boolPolyP * (boolPolyQ + 1), 0],
      ![boolPolyP + boolPolyQ, boolPolyP * boolPolyQ + 1]] := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨⟨by rw [BooleanRing.mul_self, mul_add, mul_one],
          by rw [BooleanRing.mul_self, mul_one, BooleanRing.add_self]⟩,
        ⟨by rw [BooleanRing.mul_self, one_mul, add_comm], by rw [mul_comm, one_mul]⟩⟩
/-- Under `booleanizationMvPolynomialEquiv`, the $2 \times 2$ matrix product entries map to
`(boolNimpOp, contraOp, boolXorOp, boolNandOp)`. -/
theorem booleanizationMvPolynomialEquiv_matrix_mul_entries :
    booleanizationMvPolynomialEquiv (boolPolyP * (boolPolyQ + 1)) = boolNimpOp ∧
      booleanizationMvPolynomialEquiv
        (0 : CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))) = contraOp ∧
      booleanizationMvPolynomialEquiv (boolPolyP + boolPolyQ) = boolXorOp ∧
      booleanizationMvPolynomialEquiv (boolPolyP * boolPolyQ + 1) = boolNandOp := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp
end BooleanPolynomialRing

/-! ### Four-Component Truth Vectors and $2 \times 2$ Truth Matrices -/
section TruthRepresentations
/-- Bijection between `(Fin 2 → ZMod 2) → ZMod 2` and truth vectors `Fin 4 → ZMod 2`. -/
@[expose] def binaryTruthVecEquiv : ((Fin 2 → ZMod 2) → ZMod 2) ≃ (Fin 4 → ZMod 2) where
  toFun := binaryTruthVec
  invFun v x := if x 0 = 1 then (if x 1 = 1 then v 0 else v 1) else (if x 1 = 1 then v 2 else v 3)
  left_inv f := by apply binaryBoolOp_ext <;> simp
  right_inv v := by ext k; fin_cases k <;> simp
lemma binaryTruthVecEquiv_def : binaryTruthVecEquiv.toFun = binaryTruthVec := rfl
@[simp, grind =] lemma binaryTruthVecEquiv_apply (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthVecEquiv f = binaryTruthVec f := rfl
@[simp, grind =] lemma binaryTruthVecEquiv_symm_apply (v : Fin 4 → ZMod 2) (x : Fin 2 → ZMod 2) :
    binaryTruthVecEquiv.symm v x =
      if x 0 = 1 then (if x 1 = 1 then v 0 else v 1) else (if x 1 = 1 then v 2 else v 3) := rfl
/-- Bijection between `(Fin 2 → ZMod 2) → ZMod 2` and `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
@[expose] def binaryTruthMatrixEquiv :
    ((Fin 2 → ZMod 2) → ZMod 2) ≃ Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun := binaryTruthMatrix
  invFun M x := M (if x 0 = 1 then 0 else 1) (if x 1 = 1 then 0 else 1)
  left_inv f := by apply binaryBoolOp_ext <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]
  right_inv M := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, show (1 : ZMod 2) + 1 = 0 by decide]
lemma binaryTruthMatrixEquiv_def : binaryTruthMatrixEquiv.toFun = binaryTruthMatrix := rfl
@[simp, grind =] lemma binaryTruthMatrixEquiv_apply (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthMatrixEquiv f = binaryTruthMatrix f := rfl
@[simp, grind =] lemma binaryTruthMatrixEquiv_symm_apply (M : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (x : Fin 2 → ZMod 2) :
    binaryTruthMatrixEquiv.symm M x =
      M (if x 0 = 1 then 0 else 1) (if x 1 = 1 then 0 else 1) := rfl
/-- Additive equivalence `(Fin 2 → ZMod 2) → ZMod 2` to `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
@[expose] def binaryTruthMatrixAddEquiv :
    ((Fin 2 → ZMod 2) → ZMod 2) ≃+ Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toEquiv := binaryTruthMatrixEquiv
  map_add' f g := by ext i j; simp
lemma binaryTruthMatrixAddEquiv_def :
    binaryTruthMatrixAddEquiv.toEquiv = binaryTruthMatrixEquiv := rfl
@[simp, grind =] lemma binaryTruthMatrixAddEquiv_apply (f : (Fin 2 → ZMod 2) → ZMod 2) :
    binaryTruthMatrixAddEquiv f = binaryTruthMatrix f := rfl
@[simp, grind =] lemma binaryTruthMatrixAddEquiv_symm_apply
    (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    binaryTruthMatrixAddEquiv.symm M = binaryTruthMatrixEquiv.symm M := rfl
/-- Transposing the truth matrix of `projQOp` yields the truth matrix of `projPOp`. -/
theorem transpose_binaryTruthMatrix_projQOp :
    (binaryTruthMatrix projQOp).transpose = binaryTruthMatrix projPOp := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Transposing the truth matrix of `negQOp` yields the truth matrix of `negPOp`. -/
theorem transpose_binaryTruthMatrix_negQOp :
    (binaryTruthMatrix negQOp).transpose = binaryTruthMatrix negPOp := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Output complementation adds `1` to every entry of `binaryTruthMatrix f`. -/
theorem binaryTruthMatrix_boolOutputCompl (f : (Fin 2 → ZMod 2) → ZMod 2) (i j : Fin 2) :
    binaryTruthMatrix (boolOutputCompl f) i j = binaryTruthMatrix f i j + 1 := by simp
/-- Input pullback reverses both rows and columns of `binaryTruthMatrix f`. -/
theorem binaryTruthMatrix_boolInputPullback (f : (Fin 2 → ZMod 2) → ZMod 2) (i j : Fin 2) :
    binaryTruthMatrix (boolInputPullback f) i j = binaryTruthMatrix f (i + 1) (j + 1) := by
  fin_cases i <;> fin_cases j <;>
    simp only [binaryTruthMatrix_apply, boolInputPullback_apply] <;>
    congr 1 <;> ext k <;> fin_cases k <;> decide
/-- Church duality reverses rows and columns of `binaryTruthMatrix f` and complements entries. -/
theorem binaryTruthMatrix_boolChurchDual (f : (Fin 2 → ZMod 2) → ZMod 2) (i j : Fin 2) :
    binaryTruthMatrix (boolChurchDual f) i j = binaryTruthMatrix f (i + 1) (j + 1) + 1 := by
  rw [boolChurchDual_eq_boolOutputCompl_boolInputPullback, binaryTruthMatrix_boolOutputCompl,
    binaryTruthMatrix_boolInputPullback]
end TruthRepresentations

/-! ### The Four Binary PBNF Transform Families and Unique Quadratic Decomposition -/
section PBNFFamilies
private lemma mvPoly_one_add_one : (1 : MvPolynomial (Fin 2) (ZMod 2)) + 1 = 0 := by
  rw [← map_one MvPolynomial.C, ← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
private lemma mvPoly_add_one_add_one (P : MvPolynomial (Fin 2) (ZMod 2)) :
    (P + 1) + 1 = P := by
  rw [add_assoc, mvPoly_one_add_one, add_zero]
private lemma ml_zero : IsMultilinearPoly (0 : MvPolynomial (Fin 2) (ZMod 2)) := by
  rw [isMultilinearPoly_iff]; intro m hm; simp at hm
private lemma ml_one : IsMultilinearPoly (1 : MvPolynomial (Fin 2) (ZMod 2)) := by
  rw [isMultilinearPoly_iff]; intro m hm i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h0 <;> [(subst h0; simp); exact absurd rfl hm]
private lemma ml_add {P Q : MvPolynomial (Fin 2) (ZMod 2)}
    (hP : IsMultilinearPoly P) (hQ : IsMultilinearPoly Q) : IsMultilinearPoly (P + Q) := by
  classical
  rw [isMultilinearPoly_iff] at hP hQ ⊢
  exact fun m hm i ↦ (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
    (fun h ↦ hP m h i) (fun h ↦ hQ m h i)
private lemma ml_C_mul (c : ZMod 2) {P : MvPolynomial (Fin 2) (ZMod 2)}
    (hP : IsMultilinearPoly P) : IsMultilinearPoly (MvPolynomial.C c * P) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · rw [map_zero, zero_mul]; exact ml_zero
  · rw [map_one, one_mul]; exact hP
private lemma ml_X (k : Fin 2) :
    IsMultilinearPoly (MvPolynomial.X k : MvPolynomial (Fin 2) (ZMod 2)) := by
  rw [MvPolynomial.X, isMultilinearPoly_iff]; intro m hm i
  rcases Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm) with rfl
  fin_cases k <;> fin_cases i <;> simp
private lemma ml_P : IsMultilinearPoly polyP := ml_X 0
private lemma ml_Q : IsMultilinearPoly polyQ := ml_X 1
private lemma ml_PQ : IsMultilinearPoly (polyP * polyQ) := by
  rw [polyP_def, polyQ_def, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    one_mul, isMultilinearPoly_iff]; intro m hm i
  rcases Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm) with rfl
  fin_cases i <;> simp
private lemma ml_P_Q1 : IsMultilinearPoly (polyP * (polyQ + 1)) := by
  rw [show polyP * (polyQ + 1) = polyP * polyQ + polyP by ring]; exact ml_add ml_PQ ml_P
private lemma ml_P1_Q : IsMultilinearPoly ((polyP + 1) * polyQ) := by
  rw [show (polyP + 1) * polyQ = polyP * polyQ + polyQ by ring]; exact ml_add ml_PQ ml_Q
private lemma ml_P1_Q1 : IsMultilinearPoly ((polyP + 1) * (polyQ + 1)) := by
  rw [show (polyP + 1) * (polyQ + 1) = polyP * polyQ + polyP + polyQ + 1 by ring]
  exact ml_add (ml_add (ml_add ml_PQ ml_P) ml_Q) ml_one

/-- Every normal PBNF polynomial `pbnfNormal f` is multilinear. -/
theorem isMultilinearPoly_pbnfNormal (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsMultilinearPoly (pbnfNormal f) := isMultilinearPoly_anfPoly f
/-- Every complement PBNF polynomial `pbnfCompl f` is multilinear. -/
theorem isMultilinearPoly_pbnfCompl (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsMultilinearPoly (pbnfCompl f) := isMultilinearPoly_anfPoly (boolOutputCompl f)
/-- Every pullback PBNF polynomial `pbnfPullback f` is multilinear. -/
theorem isMultilinearPoly_pbnfPullback (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsMultilinearPoly (pbnfPullback f) := isMultilinearPoly_anfPoly (boolInputPullback f)
/-- Every pullback-complement PBNF polynomial `pbnfPullbackCompl f` is multilinear. -/
theorem isMultilinearPoly_pbnfPullbackCompl (f : (Fin 2 → ZMod 2) → ZMod 2) :
    IsMultilinearPoly (pbnfPullbackCompl f) := isMultilinearPoly_anfPoly (boolChurchDual f)

@[simp, grind =] theorem eval_pbnfNormal (f : (Fin 2 → ZMod 2) → ZMod 2) (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x (pbnfNormal f) = f x := by rw [pbnfNormal_def, eval_anfPoly]
@[simp, grind =] theorem eval_pbnfCompl (f : (Fin 2 → ZMod 2) → ZMod 2) (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x (pbnfCompl f) = f x + 1 := by
  rw [pbnfCompl_def, eval_anfPoly, boolOutputCompl_apply]
@[simp, grind =] theorem eval_pbnfPullback (f : (Fin 2 → ZMod 2) → ZMod 2) (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x (pbnfPullback f) = f (fun i ↦ x i + 1) := by
  rw [pbnfPullback_def, eval_anfPoly, boolInputPullback_apply]
@[simp, grind =] theorem eval_pbnfPullbackCompl (f : (Fin 2 → ZMod 2) → ZMod 2)
    (x : Fin 2 → ZMod 2) :
    MvPolynomial.eval x (pbnfPullbackCompl f) = f (fun i ↦ x i + 1) + 1 := by
  rw [pbnfPullbackCompl_def, eval_anfPoly, boolChurchDual_apply]

/-- The complement family $\mathcal{H}'$ shifts $\mathcal{H}^*$ by adding `1`. -/
theorem pbnfCompl_eq_add_one (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfCompl f = pbnfNormal f + 1 := by rw [pbnfCompl_def, pbnfNormal_def, anfPoly_boolOutputCompl]
/-- The pullback family $\mathcal{H}''$ applies `polyInputPullback` to `pbnfNormal f`. -/
theorem pbnfPullback_eq_polyInputPullback (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfPullback f = polyInputPullback (pbnfNormal f) := by
  rw [pbnfPullback_def, pbnfNormal_def, anfPoly_boolInputPullback]
/-- The pullback-complement family $\mathcal{H}^{**}$ applies `polyInputPullback` and adds `1`. -/
theorem pbnfPullbackCompl_eq_polyInputPullback_add_one (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfPullbackCompl f = polyInputPullback (pbnfNormal f) + 1 := by
  rw [pbnfPullbackCompl_def, pbnfNormal_def, anfPoly_boolChurchDual]
/-- The pullback-complement family $\mathcal{H}^{**}$ shifts $\mathcal{H}''$ by adding `1`. -/
theorem pbnfPullbackCompl_eq_pbnfPullback_add_one (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfPullbackCompl f = pbnfPullback f + 1 := by
  rw [pbnfPullbackCompl_eq_polyInputPullback_add_one, pbnfPullback_eq_polyInputPullback]

/-- Injectivity of the normal binary PBNF transform `pbnfNormal`. -/
theorem pbnfNormal_injective : Function.Injective pbnfNormal := fun f g h ↦ by
  ext x; rw [← eval_pbnfNormal f x, ← eval_pbnfNormal g x, h]
/-- Injectivity of the complement binary PBNF transform `pbnfCompl`. -/
theorem pbnfCompl_injective : Function.Injective pbnfCompl :=
  pbnfNormal_injective.comp boolOutputCompl_involutive.injective
/-- Injectivity of the pullback binary PBNF transform `pbnfPullback`. -/
theorem pbnfPullback_injective : Function.Injective pbnfPullback :=
  pbnfNormal_injective.comp boolInputPullback_involutive.injective
/-- Injectivity of the pullback-complement binary PBNF transform `pbnfPullbackCompl`. -/
theorem pbnfPullbackCompl_injective : Function.Injective pbnfPullbackCompl :=
  pbnfNormal_injective.comp boolChurchDual_involutive.injective

/-- Bijection between `(Fin 2 → ZMod 2) → ZMod 2` and multilinear polynomials via `pbnfNormal`. -/
@[expose] noncomputable def pbnfNormalEquiv :
    ((Fin 2 → ZMod 2) → ZMod 2) ≃ {p : MvPolynomial (Fin 2) (ZMod 2) // IsMultilinearPoly p} where
  toFun f := ⟨pbnfNormal f, isMultilinearPoly_pbnfNormal f⟩
  invFun P x := MvPolynomial.eval x P.1
  left_inv f := by ext x; exact eval_pbnfNormal f x
  right_inv P := Subtype.ext (by dsimp only; rw [pbnfNormal_def]; exact anfPoly_eval_eq_self P.2)
lemma pbnfNormalEquiv_def :
    pbnfNormalEquiv.toFun = fun f ↦ ⟨pbnfNormal f, isMultilinearPoly_pbnfNormal f⟩ := rfl
@[simp, grind =] lemma coe_pbnfNormalEquiv_apply (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (pbnfNormalEquiv f : MvPolynomial (Fin 2) (ZMod 2)) = pbnfNormal f := rfl
@[simp, grind =] lemma pbnfNormalEquiv_symm_apply
    (P : {p : MvPolynomial (Fin 2) (ZMod 2) // IsMultilinearPoly p}) (x : Fin 2 → ZMod 2) :
    pbnfNormalEquiv.symm P x = MvPolynomial.eval x P.1 := rfl
/-- Bijection between `(Fin 2 → ZMod 2) → ZMod 2` and multilinear polynomials via `pbnfCompl`. -/
@[expose] noncomputable def pbnfComplEquiv :
    ((Fin 2 → ZMod 2) → ZMod 2) ≃ {p : MvPolynomial (Fin 2) (ZMod 2) // IsMultilinearPoly p} :=
  (Equiv.mk boolOutputCompl boolOutputCompl boolOutputCompl_involutive
    boolOutputCompl_involutive).trans pbnfNormalEquiv
lemma pbnfComplEquiv_def :
    pbnfComplEquiv = (Equiv.mk boolOutputCompl boolOutputCompl boolOutputCompl_involutive
      boolOutputCompl_involutive).trans pbnfNormalEquiv := rfl
@[simp, grind =] lemma coe_pbnfComplEquiv_apply (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (pbnfComplEquiv f : MvPolynomial (Fin 2) (ZMod 2)) = pbnfCompl f := rfl
@[simp, grind =] lemma pbnfComplEquiv_symm_apply
    (P : {p : MvPolynomial (Fin 2) (ZMod 2) // IsMultilinearPoly p}) (x : Fin 2 → ZMod 2) :
    pbnfComplEquiv.symm P x = MvPolynomial.eval x P.1 + 1 := boolOutputCompl_apply _ x
/-- Bijection between `(Fin 2 → ZMod 2) → ZMod 2` and multilinear polynomials via `pbnfPullback`. -/
@[expose] noncomputable def pbnfPullbackEquiv :
    ((Fin 2 → ZMod 2) → ZMod 2) ≃ {p : MvPolynomial (Fin 2) (ZMod 2) // IsMultilinearPoly p} :=
  (Equiv.mk boolInputPullback boolInputPullback boolInputPullback_involutive
    boolInputPullback_involutive).trans pbnfNormalEquiv
lemma pbnfPullbackEquiv_def :
    pbnfPullbackEquiv = (Equiv.mk boolInputPullback boolInputPullback boolInputPullback_involutive
      boolInputPullback_involutive).trans pbnfNormalEquiv := rfl
@[simp, grind =] lemma coe_pbnfPullbackEquiv_apply (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (pbnfPullbackEquiv f : MvPolynomial (Fin 2) (ZMod 2)) = pbnfPullback f := rfl
@[simp, grind =] lemma pbnfPullbackEquiv_symm_apply
    (P : {p : MvPolynomial (Fin 2) (ZMod 2) // IsMultilinearPoly p}) (x : Fin 2 → ZMod 2) :
    pbnfPullbackEquiv.symm P x = MvPolynomial.eval (fun i ↦ x i + 1) P.1 :=
  boolInputPullback_apply _ x
/-- Bijection onto multilinear polynomials induced by `pbnfPullbackCompl`. -/
@[expose] noncomputable def pbnfPullbackComplEquiv :
    ((Fin 2 → ZMod 2) → ZMod 2) ≃ {p : MvPolynomial (Fin 2) (ZMod 2) // IsMultilinearPoly p} :=
  (Equiv.mk boolChurchDual boolChurchDual boolChurchDual_involutive
    boolChurchDual_involutive).trans pbnfNormalEquiv
lemma pbnfPullbackComplEquiv_def :
    pbnfPullbackComplEquiv = (Equiv.mk boolChurchDual boolChurchDual boolChurchDual_involutive
      boolChurchDual_involutive).trans pbnfNormalEquiv := rfl
@[simp, grind =] lemma coe_pbnfPullbackComplEquiv_apply (f : (Fin 2 → ZMod 2) → ZMod 2) :
    (pbnfPullbackComplEquiv f : MvPolynomial (Fin 2) (ZMod 2)) = pbnfPullbackCompl f := rfl
@[simp, grind =] lemma pbnfPullbackComplEquiv_symm_apply
    (P : {p : MvPolynomial (Fin 2) (ZMod 2) // IsMultilinearPoly p}) (x : Fin 2 → ZMod 2) :
    pbnfPullbackComplEquiv.symm P x = MvPolynomial.eval (fun i ↦ x i + 1) P.1 + 1 :=
  boolChurchDual_apply _ x

private lemma eq_pN {f : (Fin 2 → ZMod 2) → ZMod 2} {P : MvPolynomial (Fin 2) (ZMod 2)}
    (hml : IsMultilinearPoly P)
    (heval : ∀ p q : ZMod 2, MvPolynomial.eval ![p, q] P = f ![p, q] := by intro _ _; simp) :
    pbnfNormal f = P :=
  eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_pbnfNormal f) hml fun x ↦ by
    rw [eval_pbnfNormal, fin_two_vec_eta x, heval]
private lemma zmod2_quad_eval_recover (a b c d p q : ZMod 2) :
    (a + b + c + d) * p * q + (b + d) * p + (c + d) * q + d =
      if p = 1 then (if q = 1 then a else b) else (if q = 1 then c else d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases p <;> fin_cases q <;> decide
private lemma zmod2_quad_coeff_cancel (c1 c2 c3 c4 : ZMod 2) :
    (c1, c2, c3, c4) = ((c1 + c2 + c3 + c4) + (c2 + c4) + (c3 + c4) + c4,
       (c2 + c4) + c4, (c3 + c4) + c4, c4) := by
  fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> fin_cases c4 <;> decide

/-- Explicit quadratic expansion of `pbnfNormal f` in terms of `pbnfQuadraticCoeffs f`. -/
theorem pbnfNormal_eq_quadratic_pbnfQuadraticCoeffs (f : (Fin 2 → ZMod 2) → ZMod 2) :
    pbnfNormal f = MvPolynomial.C (pbnfQuadraticCoeffs f).1 * polyP * polyQ +
      MvPolynomial.C (pbnfQuadraticCoeffs f).2.1 * polyP +
      MvPolynomial.C (pbnfQuadraticCoeffs f).2.2.1 * polyQ +
      MvPolynomial.C (pbnfQuadraticCoeffs f).2.2.2 := by
  refine eq_pN ?_ fun p q ↦ ?_
  · have hC : IsMultilinearPoly
        (MvPolynomial.C (pbnfQuadraticCoeffs f).2.2.2 : MvPolynomial (Fin 2) (ZMod 2)) := by
      rw [← mul_one (MvPolynomial.C _)]; exact ml_C_mul _ ml_one
    have hPQ : IsMultilinearPoly (MvPolynomial.C (pbnfQuadraticCoeffs f).1 * polyP * polyQ) := by
      rw [mul_assoc]; exact ml_C_mul _ ml_PQ
    exact ml_add (ml_add (ml_add hPQ (ml_C_mul _ ml_P)) (ml_C_mul _ ml_Q)) hC
  · simp only [pbnfQuadraticCoeffs_def, map_add, map_mul, MvPolynomial.eval_C, eval_polyP,
      eval_polyQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [zmod2_quad_eval_recover]
    rcases zmod2_eq_zero_or_one p with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one q with rfl | rfl <;> simp

/-- Uniqueness of the quadratic coefficients `(a₁, a₂, a₃, a₄)` representing `pbnfNormal f`. -/
theorem eq_pbnfQuadraticCoeffs_of_pbnfNormal_eq {f : (Fin 2 → ZMod 2) → ZMod 2}
    {c : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2}
    (hc : pbnfNormal f = MvPolynomial.C c.1 * polyP * polyQ + MvPolynomial.C c.2.1 * polyP +
        MvPolynomial.C c.2.2.1 * polyQ + MvPolynomial.C c.2.2.2) :
    c = pbnfQuadraticCoeffs f := by
  rcases c with ⟨c1, c2, c3, c4⟩
  have hev : ∀ p q : ZMod 2, f ![p, q] = c1 * p * q + c2 * p + c3 * q + c4 := fun p q ↦ by
    simpa only [eval_pbnfNormal, map_add, map_mul, MvPolynomial.eval_C, eval_polyP, eval_polyQ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      congrArg (MvPolynomial.eval ![p, q]) hc
  rw [pbnfQuadraticCoeffs_def, show f ![0, 0] = c4 by simpa using hev 0 0,
    show f ![0, 1] = c3 + c4 by simpa using hev 0 1,
    show f ![1, 0] = c2 + c4 by simpa using hev 1 0,
    show f ![1, 1] = c1 + c2 + c3 + c4 by simpa using hev 1 1]
  exact zmod2_quad_coeff_cancel c1 c2 c3 c4

/-- Unique quadratic PBNF representation `a₁ p q + a₂ p + a₃ q + a₄` of `f`. -/
theorem existsUnique_quadratic_pbnfNormal (f : (Fin 2 → ZMod 2) → ZMod 2) :
    ∃! c : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
      pbnfNormal f = MvPolynomial.C c.1 * polyP * polyQ + MvPolynomial.C c.2.1 * polyP +
          MvPolynomial.C c.2.2.1 * polyQ + MvPolynomial.C c.2.2.2 :=
  ⟨pbnfQuadraticCoeffs f, pbnfNormal_eq_quadratic_pbnfQuadraticCoeffs f,
    fun _ hc ↦ eq_pbnfQuadraticCoeffs_of_pbnfNormal_eq hc⟩

/-! ### Normal Family $\mathcal{H}^*$ Truth Vectors and PBNF Polynomials -/

private lemma mkVec {f : (Fin 2 → ZMod 2) → ZMod 2} {a b c d : ZMod 2}
    (h : f ![1, 1] = a ∧ f ![1, 0] = b ∧ f ![0, 1] = c ∧ f ![0, 0] = d := by decide) :
    binaryTruthVec f = ![a, b, c, d] := by
  rcases h with ⟨h0, h1, h2, h3⟩; ext k; fin_cases k <;> assumption

/-- Truth vector `![1, 0, 0, 0]` of binary conjunction `boolAndOp`. -/
theorem binaryTruthVec_boolAndOp : binaryTruthVec boolAndOp = ![1, 0, 0, 0] := mkVec
/-- Truth vector `![1, 1, 0, 0]` of the first coordinate selector `projPOp`. -/
theorem binaryTruthVec_projPOp : binaryTruthVec projPOp = ![1, 1, 0, 0] := mkVec
/-- Truth vector `![0, 0, 1, 1]` of the negated first coordinate selector `negPOp`. -/
theorem binaryTruthVec_negPOp : binaryTruthVec negPOp = ![0, 0, 1, 1] := mkVec
/-- Truth vector `![1, 0, 1, 0]` of the second coordinate selector `projQOp`. -/
theorem binaryTruthVec_projQOp : binaryTruthVec projQOp = ![1, 0, 1, 0] := mkVec
/-- Truth vector `![0, 1, 0, 1]` of the negated second coordinate selector `negQOp`. -/
theorem binaryTruthVec_negQOp : binaryTruthVec negQOp = ![0, 1, 0, 1] := mkVec
/-- Truth vector `![1, 1, 1, 0]` of binary disjunction `boolOrOp`. -/
theorem binaryTruthVec_boolOrOp : binaryTruthVec boolOrOp = ![1, 1, 1, 0] := mkVec
/-- Truth vector `![1, 0, 1, 1]` of material implication `boolImpOp`. -/
theorem binaryTruthVec_boolImpOp : binaryTruthVec boolImpOp = ![1, 0, 1, 1] := mkVec
/-- Truth vector `![1, 1, 0, 1]` of converse implication `boolConvImpOp`. -/
theorem binaryTruthVec_boolConvImpOp : binaryTruthVec boolConvImpOp = ![1, 1, 0, 1] := mkVec
/-- Truth vector `![0, 1, 0, 0]` of nonimplication `boolNimpOp`. -/
theorem binaryTruthVec_boolNimpOp : binaryTruthVec boolNimpOp = ![0, 1, 0, 0] := mkVec
/-- Truth vector `![0, 0, 1, 0]` of converse nonimplication `boolConvNimpOp`. -/
theorem binaryTruthVec_boolConvNimpOp : binaryTruthVec boolConvNimpOp = ![0, 0, 1, 0] := mkVec
/-- Truth vector `![1, 0, 0, 1]` of biconditional `boolIffOp`. -/
theorem binaryTruthVec_boolIffOp : binaryTruthVec boolIffOp = ![1, 0, 0, 1] := mkVec
/-- Truth vector `![0, 1, 1, 1]` of Sheffer stroke `boolNandOp`. -/
theorem binaryTruthVec_boolNandOp : binaryTruthVec boolNandOp = ![0, 1, 1, 1] := mkVec
/-- Truth vector `![0, 0, 0, 1]` of Peirce arrow `boolNorOp`. -/
theorem binaryTruthVec_boolNorOp : binaryTruthVec boolNorOp = ![0, 0, 0, 1] := mkVec
/-- Truth vector `![0, 1, 1, 0]` of exclusive-or `boolXorOp`. -/
theorem binaryTruthVec_boolXorOp : binaryTruthVec boolXorOp = ![0, 1, 1, 0] := mkVec
/-- Truth vector `![1, 1, 1, 1]` of tautology `tautOp`. -/
theorem binaryTruthVec_tautOp : binaryTruthVec tautOp = ![1, 1, 1, 1] := mkVec
/-- Truth vector `![0, 0, 0, 0]` of contradiction `contraOp`. -/
theorem binaryTruthVec_contraOp : binaryTruthVec contraOp = ![0, 0, 0, 0] := mkVec

/-- Normal PBNF polynomial `pbnfNormal boolAndOp = polyP * polyQ`. -/
theorem pbnfNormal_boolAndOp : pbnfNormal boolAndOp = polyP * polyQ := eq_pN ml_PQ
/-- Normal PBNF polynomial `pbnfNormal projPOp = polyP`. -/
theorem pbnfNormal_projPOp : pbnfNormal projPOp = polyP := eq_pN ml_P
/-- Normal PBNF polynomial `pbnfNormal negPOp = polyP + 1`. -/
theorem pbnfNormal_negPOp : pbnfNormal negPOp = polyP + 1 := eq_pN (ml_add ml_P ml_one)
/-- Normal PBNF polynomial `pbnfNormal projQOp = polyQ`. -/
theorem pbnfNormal_projQOp : pbnfNormal projQOp = polyQ := eq_pN ml_Q
/-- Normal PBNF polynomial `pbnfNormal negQOp = polyQ + 1`. -/
theorem pbnfNormal_negQOp : pbnfNormal negQOp = polyQ + 1 := eq_pN (ml_add ml_Q ml_one)
/-- Factored normal PBNF polynomial `pbnfNormal boolOrOp = (polyP + 1) * (polyQ + 1) + 1`. -/
theorem pbnfNormal_boolOrOp : pbnfNormal boolOrOp = (polyP + 1) * (polyQ + 1) + 1 :=
  eq_pN (ml_add ml_P1_Q1 ml_one) fun p q ↦ by
    rcases zmod2_eq_zero_or_one p with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one q with rfl | rfl <;> simp [BooleanRing.add_self]
/-- Expanded quadratic normal form `pbnfNormal boolOrOp = polyP * polyQ + polyP + polyQ`. -/
theorem pbnfNormal_boolOrOp_expanded : pbnfNormal boolOrOp = polyP * polyQ + polyP + polyQ := by
  rw [pbnfNormal_boolOrOp,
    show (polyP + 1) * (polyQ + 1) + 1 = polyP * polyQ + polyP + polyQ + (1 + 1) by ring,
    mvPoly_one_add_one, add_zero]
/-- Normal PBNF polynomial `pbnfNormal boolImpOp = polyP * (polyQ + 1) + 1`. -/
theorem pbnfNormal_boolImpOp : pbnfNormal boolImpOp = polyP * (polyQ + 1) + 1 :=
  eq_pN (ml_add ml_P_Q1 ml_one)
/-- Normal PBNF polynomial `pbnfNormal boolConvImpOp = (polyP + 1) * polyQ + 1`. -/
theorem pbnfNormal_boolConvImpOp : pbnfNormal boolConvImpOp = (polyP + 1) * polyQ + 1 :=
  eq_pN (ml_add ml_P1_Q ml_one)
/-- Normal PBNF polynomial `pbnfNormal boolNimpOp = polyP * (polyQ + 1)`. -/
theorem pbnfNormal_boolNimpOp : pbnfNormal boolNimpOp = polyP * (polyQ + 1) := eq_pN ml_P_Q1
/-- Normal PBNF polynomial `pbnfNormal boolConvNimpOp = (polyP + 1) * polyQ`. -/
theorem pbnfNormal_boolConvNimpOp : pbnfNormal boolConvNimpOp = (polyP + 1) * polyQ := eq_pN ml_P1_Q
/-- Normal PBNF polynomial `pbnfNormal boolIffOp = polyP + polyQ + 1`. -/
theorem pbnfNormal_boolIffOp : pbnfNormal boolIffOp = polyP + polyQ + 1 :=
  eq_pN (ml_add (ml_add ml_P ml_Q) ml_one)
/-- Normal PBNF polynomial `pbnfNormal boolNandOp = polyP * polyQ + 1`. -/
theorem pbnfNormal_boolNandOp : pbnfNormal boolNandOp = polyP * polyQ + 1 :=
  eq_pN (ml_add ml_PQ ml_one)
/-- Normal PBNF polynomial `pbnfNormal boolNorOp = (polyP + 1) * (polyQ + 1)`. -/
theorem pbnfNormal_boolNorOp : pbnfNormal boolNorOp = (polyP + 1) * (polyQ + 1) := eq_pN ml_P1_Q1
/-- Normal PBNF polynomial `pbnfNormal boolXorOp = polyP + polyQ`. -/
theorem pbnfNormal_boolXorOp : pbnfNormal boolXorOp = polyP + polyQ := eq_pN (ml_add ml_P ml_Q)
/-- Normal PBNF polynomial `pbnfNormal tautOp = 1`. -/
theorem pbnfNormal_tautOp : pbnfNormal tautOp = 1 := eq_pN ml_one
/-- Normal PBNF polynomial `pbnfNormal contraOp = 0`. -/
theorem pbnfNormal_contraOp : pbnfNormal contraOp = 0 := eq_pN ml_zero

/-- Pointwise product `(1100)(1010) = (1000)` of `projPOp` and `projQOp` equals `boolAndOp`. -/
theorem projPOp_mul_projQOp : projPOp * projQOp = boolAndOp := op_ext
/-- Pointwise sum `1100 + 1010 + 1000 = 1110` of `projPOp`, `projQOp`, and `boolAndOp` equals
`boolOrOp`. -/
theorem projPOp_add_projQOp_add_boolAndOp : projPOp + projQOp + boolAndOp = boolOrOp := op_ext
/-- Pointwise sum `1000 + 1100 + 1111 = 1011` of `boolAndOp`, `projPOp`, and `tautOp` equals
`boolImpOp`. -/
theorem boolAndOp_add_projPOp_add_tautOp : boolAndOp + projPOp + tautOp = boolImpOp := op_ext
/-- Pointwise sum `1000 + 1010 + 1111 = 1101` of `boolAndOp`, `projQOp`, and `tautOp` equals
`boolConvImpOp`. -/
theorem boolAndOp_add_projQOp_add_tautOp : boolAndOp + projQOp + tautOp = boolConvImpOp := op_ext
/-- Pointwise product `(1011)(1101) = (1001)` of `boolImpOp` and `boolConvImpOp` equals
`boolIffOp`. -/
theorem boolImpOp_mul_boolConvImpOp : boolImpOp * boolConvImpOp = boolIffOp := op_ext
/-- Pointwise sum `1100 + 1010 + 1111 = 1001` of `projPOp`, `projQOp`, and `tautOp` equals
`boolIffOp`. -/
theorem projPOp_add_projQOp_add_tautOp : projPOp + projQOp + tautOp = boolIffOp := op_ext
/-- Pointwise expression `(1100)(1010) + 1111 = 0111` for `boolNandOp`. -/
theorem projPOp_mul_projQOp_add_tautOp : projPOp * projQOp + tautOp = boolNandOp := op_ext
/-- Pointwise sum `1110 + 1111 = 0001` of `boolOrOp` and `tautOp` equals `boolNorOp`. -/
theorem boolOrOp_add_tautOp : boolOrOp + tautOp = boolNorOp := op_ext
/-- Pointwise sum `1100 + 1010 = 0110` of `projPOp` and `projQOp` equals `boolXorOp`. -/
theorem projPOp_add_projQOp : projPOp + projQOp = boolXorOp := op_ext
end PBNFFamilies

/-! ### Boolean Algebra Laws and Connective Elimination in $\mathcal{H}^*$ -/

section BooleanAlgebraAndElimination
/-- Right identity `0` for `boolOrOp`: `boolOrOp ![p, 0] = p` (Lemma 2.1). -/
theorem boolOrOp_zero_right (p : ZMod 2) : boolOrOp ![p, 0] = p := by simp
/-- Polynomial identity `(polyP + 1) * (0 + 1) + 1 = polyP` for disjunction with `0`. -/
theorem polyP_or_zero : (polyP + 1) * (0 + 1) + 1 = polyP := by simp [mvPoly_add_one_add_one]
/-- Fiber inverse identity `pbnfNormalEquiv.symm ⟨polyP, _⟩ = projPOp` (`g⁻¹(p) = p`). -/
theorem pbnfNormalEquiv_symm_polyP :
    pbnfNormalEquiv.symm ⟨polyP, pbnfNormal_projPOp ▸ isMultilinearPoly_pbnfNormal projPOp⟩ =
      projPOp := by
  ext x; simp
/-- Right identity `1` for `boolAndOp`: `boolAndOp ![p, 1] = p` (Lemma 2.1). -/
theorem boolAndOp_one_right (p : ZMod 2) : boolAndOp ![p, 1] = p := by simp
/-- Polynomial identity `polyP * 1 = polyP` for conjunction with `1`. -/
theorem polyP_mul_one : polyP * 1 = polyP := mul_one polyP
/-- Right annihilator `1` for `boolOrOp`: `boolOrOp ![p, 1] = 1`. -/
theorem boolOrOp_one_right (p : ZMod 2) : boolOrOp ![p, 1] = 1 := by
  rcases zmod2_eq_zero_or_one p with rfl | rfl <;> decide
/-- Polynomial annihilator identity `(polyP + 1) * (1 + 1) + 1 = 1` for disjunction with `1`. -/
theorem polyP_or_one : (polyP + 1) * (1 + 1) + 1 = 1 := by simp [mvPoly_one_add_one]
/-- Right annihilator `0` for `boolAndOp`: `boolAndOp ![p, 0] = 0` (Lemma 2.1). -/
theorem boolAndOp_zero_right (p : ZMod 2) : boolAndOp ![p, 0] = 0 := by simp
/-- Polynomial annihilator identity `polyP * 0 = 0` for conjunction with `0`. -/
theorem polyP_mul_zero : polyP * 0 = 0 := mul_zero polyP
/-- Idempotence of `boolOrOp`: `boolOrOp ![p, p] = p`. -/
theorem boolOrOp_self (p : ZMod 2) : boolOrOp ![p, p] = p := by
  rcases zmod2_eq_zero_or_one p with rfl | rfl <;> decide
/-- Idempotence `(boolPolyP + 1) * (boolPolyP + 1) + 1 = boolPolyP` in $\mathcal{B}_2$. -/
theorem boolPolyP_or_self : (boolPolyP + 1) * (boolPolyP + 1) + 1 = boolPolyP := by
  rw [BooleanRing.mul_self, add_one_add_one]
/-- Idempotence of `boolAndOp`: `boolAndOp ![p, p] = p`. -/
theorem boolAndOp_self (p : ZMod 2) : boolAndOp ![p, p] = p := by
  rcases zmod2_eq_zero_or_one p with rfl | rfl <;> decide
/-- Idempotence `boolPolyP * boolPolyP = boolPolyP` in $\mathcal{B}_2$. -/
theorem boolPolyP_mul_self : boolPolyP * boolPolyP = boolPolyP := BooleanRing.mul_self boolPolyP
/-- Disjunctive absorption law `boolOrOp ![p, boolAndOp ![q, p]] = p`. -/
theorem boolOrOp_boolAndOp_self (p q : ZMod 2) : boolOrOp ![p, boolAndOp ![q, p]] = p := by
  rcases zmod2_eq_zero_or_one p with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one q with rfl | rfl <;> decide
/-- Disjunctive absorption `(boolPolyP + 1) * (boolPolyP * boolPolyQ + 1) + 1 = boolPolyP`. -/
theorem boolPolyP_or_and_self : (boolPolyP + 1) * (boolPolyP * boolPolyQ + 1) + 1 = boolPolyP := by
  calc (boolPolyP + 1) * (boolPolyP * boolPolyQ + 1) + 1
      = (boolPolyP * boolPolyP) * boolPolyQ + boolPolyP * boolPolyQ + boolPolyP + (1 + 1) := by ring
    _ = boolPolyP := by
      rw [BooleanRing.mul_self, BooleanRing.add_self, BooleanRing.add_self, zero_add, add_zero]
/-- Conjunctive absorption law `boolAndOp ![p, boolOrOp ![q, p]] = p`. -/
theorem boolAndOp_boolOrOp_self (p q : ZMod 2) : boolAndOp ![p, boolOrOp ![q, p]] = p := by
  rcases zmod2_eq_zero_or_one p with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one q with rfl | rfl <;> decide
/-- Conjunctive absorption `boolPolyP * ((boolPolyP + 1) * (boolPolyQ + 1) + 1) = boolPolyP`. -/
theorem boolPolyP_and_or_self :
    boolPolyP * ((boolPolyP + 1) * (boolPolyQ + 1) + 1) = boolPolyP := by
  calc boolPolyP * ((boolPolyP + 1) * (boolPolyQ + 1) + 1)
      = (boolPolyP * boolPolyP) * boolPolyQ + boolPolyP * boolPolyQ +
          (boolPolyP * boolPolyP + boolPolyP) + boolPolyP := by ring
    _ = boolPolyP := by
      rw [BooleanRing.mul_self, BooleanRing.add_self, BooleanRing.add_self, zero_add, zero_add]
/-- Constant evaluation `boolOrOp ![1, 1] = 1` (Lemma 2.1). -/
theorem boolOrOp_one_one : boolOrOp ![1, 1] = 1 := by decide
/-- Constant evaluation `boolAndOp ![1, 1] = 1` (Lemma 2.1). -/
theorem boolAndOp_one_one : boolAndOp ![1, 1] = 1 := by decide
/-- Constant evaluation `boolOrOp ![1, 0] = 1` (Lemma 2.1). -/
theorem boolOrOp_one_zero : boolOrOp ![1, 0] = 1 := by decide
/-- Constant evaluation `boolAndOp ![1, 0] = 0` (Lemma 2.1). -/
theorem boolAndOp_one_zero : boolAndOp ![1, 0] = 0 := by decide
/-- Constant evaluation `boolOrOp ![0, 0] = 0` (Lemma 2.1). -/
theorem boolOrOp_zero_zero : boolOrOp ![0, 0] = 0 := by decide
/-- Constant evaluation `boolAndOp ![0, 0] = 0` (Lemma 2.1). -/
theorem boolAndOp_zero_zero : boolAndOp ![0, 0] = 0 := by decide
/-- Conditional evaluation `boolImpOp ![1, 0] = 0` (Lemma 2.1). -/
theorem boolImpOp_one_zero : boolImpOp ![1, 0] = 0 := by decide
/-- Conditional evaluation `boolImpOp ![0, 1] = 1` (Lemma 2.1). -/
theorem boolImpOp_zero_one : boolImpOp ![0, 1] = 1 := by decide
/-- Conditional evaluation `boolImpOp ![0, 0] = 1` (Lemma 2.1). -/
theorem boolImpOp_zero_zero : boolImpOp ![0, 0] = 1 := by decide
/-- Conditional evaluation `boolImpOp ![1, 1] = 1` (Lemma 2.1). -/
theorem boolImpOp_one_one : boolImpOp ![1, 1] = 1 := by decide
/-- Vacuous truth of material implication when the antecedent is `0`: `boolImpOp ![0, q] = 1`
(Lemma 2.1). -/
theorem boolImpOp_zero_left (q : ZMod 2) : boolImpOp ![0, q] = 1 := by simp
/-- Connective-elimination identity `¬(p ⇒ ¬q) = p ∧ q`. -/
theorem boolAndOp_eq_not_imp_not :
    (fun x : Fin 2 → ZMod 2 ↦ boolNotOp ![boolImpOp ![x 0, boolNotOp ![x 1]]]) = boolAndOp := op_ext
/-- Connective-elimination identity `¬(p ↑ q) = p ∧ q`. -/
theorem boolAndOp_eq_not_nand :
    (fun x : Fin 2 → ZMod 2 ↦ boolNotOp ![boolNandOp x]) = boolAndOp := op_ext
/-- Connective-elimination identity `(p ↑ q) ↑ (p ↑ q) = p ∧ q`. -/
theorem boolAndOp_eq_nand_self :
    (fun x : Fin 2 → ZMod 2 ↦ boolNandOp ![boolNandOp x, boolNandOp x]) = boolAndOp := op_ext
/-- Counterexample at `![0, 0]` refuting `(p ↑ q)(p ↑ q) = p ∧ q`
(`boolNandOp * boolNandOp ≠ boolAndOp`). -/
theorem boolNandOp_mul_self_ne_boolAndOp : boolNandOp * boolNandOp ≠ boolAndOp :=
  fun h ↦ absurd (congr_fun h ![0, 0]) (by decide)
/-- In $\mathcal{B}_2$,
`(boolPolyP * boolPolyQ + 1) * (boolPolyP * boolPolyQ + 1) ≠ boolPolyP * boolPolyQ`. -/
theorem boolPoly_nand_sq_ne_and :
    (boolPolyP * boolPolyQ + 1) * (boolPolyP * boolPolyQ + 1) ≠ boolPolyP * boolPolyQ := by
  rw [BooleanRing.mul_self]
  intro h
  have hev := congrArg (fun g ↦ booleanizationMvPolynomialEquiv g ![0, 0]) h
  simp at hev
/-- Connective-elimination identity `p ⇏ ¬q = p ∧ q`. -/
theorem boolAndOp_eq_nimp_not :
    (fun x : Fin 2 → ZMod 2 ↦ boolNimpOp ![x 0, boolNotOp ![x 1]]) = boolAndOp := op_ext
/-- Connective-elimination identity `¬p ⇍ q = p ∧ q`. -/
theorem boolAndOp_eq_convNimp_not :
    (fun x : Fin 2 → ZMod 2 ↦ boolConvNimpOp ![boolNotOp ![x 0], x 1]) = boolAndOp := op_ext
/-- Connective-elimination identity `p ⇒ q = ¬p ∨ q`. -/
theorem boolImpOp_eq_or_not_left :
    boolImpOp = fun x : Fin 2 → ZMod 2 ↦ boolOrOp ![boolNotOp ![x 0], x 1] := op_ext
end BooleanAlgebraAndElimination

end Papers.arxiv_2602_11848
