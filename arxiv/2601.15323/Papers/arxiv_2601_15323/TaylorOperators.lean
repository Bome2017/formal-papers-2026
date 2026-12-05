module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15323.Method

import Mathlib.Tactic

/-!
# Normalized Taylor Multilinear Operators and Fifth-Order Error Operator

Formalizes the normalized Taylor multilinear operators `coeffA` (`A_j = (j!)⁻¹ F'(α)⁻¹ D^j F(α)`),
directional derivative linear operators `dirOpB`, the trilinear inner-stage operator
`threePointInnerOp3`, and the bounded 5-linear error operator `threePointErrorOp5` governing the
leading `O(‖e‖⁵)` error of `threePointStep` around a simple root `α` in a real normed space.

## Main declarations

* `coeffA`, `coeffA_def`, `coeffA_apply`, `coeffA2`, `coeffA3`, `coeffA4`,
  `iteratedFDeriv_normalizedResidual_zero_eq_factorial_smul_coeffA`, `coeffA2_symm`:
  normalized `j`-linear Taylor operators `A_j` at `α`.
* `dirOpB`, `dirOpB_zero`, `dirOpB_succ_apply`, `norm_dirOpB_succ_le`,
  `dirOpB_two_apply`, `dirOpB_three_apply`, `dirOpB_four_apply`, `dirOpB_two_symm`:
  directional linear operator `v ↦ A_j(v, e, …, e)` arising in the expansion of `F'(α + e)`.
* `threePointInnerOp3`, `threePointInnerOp3_apply`, `threePointErrorOp5`,
  `threePointErrorOp5_apply`, `threePointErrorOp5_diagonal`: bounded 5-linear error operator
  whose diagonal evaluation is
  `2 • coeffA2 F α ![z₃ e, coeffA2 F α ![e, e]] - 2 • coeffA2 F α ![coeffA2 F α ![z₃ e, e], e]`.

## Source correspondence

* `ARTICULO_YORMAN__CARLOSARXIV.tex` (`arXiv:2601.15323v1`),
  Section 3, Theorem 1 (lines 166–350):
  - Taylor coefficient operators `A_j` (line 178): `coeffA`, `coeffA2`, `coeffA3`, `coeffA4`.
  - Derivative expansion (line 180): `dirOpB`.
  - Leading 5th-order error operator: `threePointInnerOp3`, `threePointErrorOp5`.

## Formalization notes

* In `arXiv:2601.15323v1`, Section 3, Theorem 1 assumes implicitly that `A₂` is associative.
  Without associativity of `A₂`, the diagonal evaluation `threePointErrorOp5 F α (fun _ ↦ e)`
  is nonzero in general; see `OrderFiveConvergence.lean` and `Counterexamples.lean`.
-/

@[expose] public section

open scoped Topology Ring Nat
open Filter Set Metric Finset

namespace Papers.arxiv_2601_15323

/-! ### Normalized Taylor coefficient operators and directional operators -/

section TaylorOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized `j`-linear Taylor operator `A_j = (j!)⁻¹ F'(α)⁻¹ D^j F(α)` at `α`. -/
noncomputable def coeffA (j : ℕ) (F : E → E) (α : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) E :=
  ((j ! : ℝ)⁻¹) • (fderiv ℝ F α).inverse.compContinuousMultilinearMap (iteratedFDeriv ℝ j F α)

/-- Unfolding lemma for `coeffA`. -/
theorem coeffA_def (j : ℕ) (F : E → E) (α : E) : coeffA j F α =
    ((j ! : ℝ)⁻¹) • (fderiv ℝ F α).inverse.compContinuousMultilinearMap (iteratedFDeriv ℝ j F α) :=
  rfl

/-- Application formula for `coeffA`. -/
@[simp]
theorem coeffA_apply (j : ℕ) (F : E → E) (α : E) (m : Fin j → E) :
    coeffA j F α m = ((j ! : ℝ)⁻¹) • (fderiv ℝ F α).inverse (iteratedFDeriv ℝ j F α m) := rfl

/-- Quadratic normalized Taylor operator `A₂ = (2!)⁻¹ F'(α)⁻¹ D² F(α)`. -/
noncomputable def coeffA2 (F : E → E) (α : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) E := coeffA 2 F α

/-- Unfolding lemma for `coeffA2`. -/
theorem coeffA2_def (F : E → E) (α : E) : coeffA2 F α = coeffA 2 F α := rfl

/-- Application formula for `coeffA2`. -/
@[simp]
theorem coeffA2_apply (F : E → E) (α : E) (m : Fin 2 → E) :
    coeffA2 F α m = ((2 : ℕ)! : ℝ)⁻¹ • (fderiv ℝ F α).inverse (iteratedFDeriv ℝ 2 F α m) := rfl

/-- Cubic normalized Taylor operator `A₃ = (3!)⁻¹ F'(α)⁻¹ D³ F(α)`. -/
noncomputable def coeffA3 (F : E → E) (α : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) E := coeffA 3 F α

/-- Unfolding lemma for `coeffA3`. -/
theorem coeffA3_def (F : E → E) (α : E) : coeffA3 F α = coeffA 3 F α := rfl

/-- Application formula for `coeffA3`. -/
@[simp]
theorem coeffA3_apply (F : E → E) (α : E) (m : Fin 3 → E) :
    coeffA3 F α m = ((3 : ℕ)! : ℝ)⁻¹ • (fderiv ℝ F α).inverse (iteratedFDeriv ℝ 3 F α m) := rfl

/-- Quartic normalized Taylor operator `A₄ = (4!)⁻¹ F'(α)⁻¹ D⁴ F(α)`. -/
noncomputable def coeffA4 (F : E → E) (α : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 ↦ E) E := coeffA 4 F α

/-- Unfolding lemma for `coeffA4`. -/
theorem coeffA4_def (F : E → E) (α : E) : coeffA4 F α = coeffA 4 F α := rfl

/-- Application formula for `coeffA4`. -/
@[simp]
theorem coeffA4_apply (F : E → E) (α : E) (m : Fin 4 → E) :
    coeffA4 F α m = ((4 : ℕ)! : ℝ)⁻¹ • (fderiv ℝ F α).inverse (iteratedFDeriv ℝ 4 F α m) := rfl

/-- Relation between `iteratedFDeriv ℝ j (normalizedResidual F α) 0` and `coeffA j F α`. -/
theorem iteratedFDeriv_normalizedResidual_zero_eq_factorial_smul_coeffA
    {j : ℕ} {F : E → E} {α : E} (hF : ContDiffAt ℝ j F α) :
    iteratedFDeriv ℝ j (normalizedResidual F α) 0 = (j ! : ℝ) • coeffA j F α := by
  rw [iteratedFDeriv_normalizedResidual_zero hF, coeffA_def, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_smul]

/-- Symmetry of `coeffA2 F α` when `F` is `C²` at `α`. -/
theorem coeffA2_symm {F : E → E} {α : E} (hF : ContDiffAt ℝ 2 F α) (u v : E) :
    coeffA2 F α ![u, v] = coeffA2 F α ![v, u] := by
  simp only [coeffA2_apply]; congr 2
  have hcons : (![u, v] : Fin 2 → E) = Fin.cons u (fun _ : Fin 1 ↦ v) := by
    ext i; fin_cases i <;> rfl
  have hsnoc : (![v, u] : Fin 2 → E) = Fin.snoc (fun _ : Fin 1 ↦ v) u := by
    ext i; fin_cases i <;> rfl
  rw [hcons, hsnoc, iteratedFDeriv_cons_eq_snoc hF]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma fin_cons_update_zero {k : ℕ} (v w e : E) :
    (Fin.cons w (fun _ : Fin k ↦ e) : Fin (k + 1) → E) =
      Function.update (Fin.cons v (fun _ : Fin k ↦ e) : Fin (k + 1) → E) 0 w := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

/-- Directional linear operator `v ↦ coeffA j F α (Fin.cons v (fun _ ↦ e))` for `j = k + 1`
(and `0` for `j = 0`), representing the `(j - 1)`-homogeneous term `A_j e^{j-1}` in the
expansion of `F'(α)⁻¹ F'(α + e)`. -/
noncomputable def dirOpB (j : ℕ) (F : E → E) (α e : E) : E →L[ℝ] E :=
  match j with
  | 0 => 0
  | k + 1 =>
    LinearMap.mkContinuous
      { toFun := fun v ↦ coeffA (k + 1) F α (Fin.cons v (fun _ ↦ e))
        map_add' := fun v₁ v₂ ↦ by
          rw [fin_cons_update_zero v₁ (v₁ + v₂) e, ContinuousMultilinearMap.map_update_add,
            ← fin_cons_update_zero v₁ v₁ e, ← fin_cons_update_zero v₁ v₂ e]
        map_smul' := fun c v ↦ by
          rw [fin_cons_update_zero v (c • v) e, ContinuousMultilinearMap.map_update_smul,
            ← fin_cons_update_zero v v e, RingHom.id_apply] }
      (‖coeffA (k + 1) F α‖ * ‖e‖ ^ k) fun v ↦ by
        have h := (coeffA (k + 1) F α).le_opNorm (Fin.cons v (fun _ : Fin k ↦ e))
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const,
          Finset.card_fin] at h
        rwa [mul_comm ‖v‖ (‖e‖ ^ k), ← mul_assoc] at h

/-- `dirOpB 0 F α e` is the zero operator. -/
@[simp]
theorem dirOpB_zero (F : E → E) (α e : E) : dirOpB 0 F α e = 0 := rfl

/-- Application formula for `dirOpB (k + 1) F α e`. -/
@[simp]
theorem dirOpB_succ_apply (k : ℕ) (F : E → E) (α e v : E) :
    dirOpB (k + 1) F α e v = coeffA (k + 1) F α (Fin.cons v (fun _ ↦ e)) := rfl

/-- Operator norm bound `‖dirOpB (k + 1) F α e‖ ≤ ‖coeffA (k + 1) F α‖ * ‖e‖ ^ k`. -/
theorem norm_dirOpB_succ_le (k : ℕ) (F : E → E) (α e : E) :
    ‖dirOpB (k + 1) F α e‖ ≤ ‖coeffA (k + 1) F α‖ * ‖e‖ ^ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h := (coeffA (k + 1) F α).le_opNorm (Fin.cons v (fun _ : Fin k ↦ e))
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const,
    Finset.card_fin] at h
  rwa [mul_comm ‖v‖ (‖e‖ ^ k), ← mul_assoc] at h

/-- Explicit evaluation `dirOpB 2 F α e v = coeffA2 F α ![v, e]`. -/
theorem dirOpB_two_apply (F : E → E) (α e v : E) : dirOpB 2 F α e v = coeffA2 F α ![v, e] := by
  rw [dirOpB_succ_apply, ← coeffA2_def]; congr 1; ext i; fin_cases i <;> rfl

/-- Explicit evaluation `dirOpB 3 F α e v = coeffA3 F α ![v, e, e]`. -/
theorem dirOpB_three_apply (F : E → E) (α e v : E) :
    dirOpB 3 F α e v = coeffA3 F α ![v, e, e] := by
  rw [dirOpB_succ_apply, ← coeffA3_def]; congr 1; ext i; fin_cases i <;> rfl

/-- Explicit evaluation `dirOpB 4 F α e v = coeffA4 F α ![v, e, e, e]`. -/
theorem dirOpB_four_apply (F : E → E) (α e v : E) :
    dirOpB 4 F α e v = coeffA4 F α ![v, e, e, e] := by
  rw [dirOpB_succ_apply, ← coeffA4_def]; congr 1; ext i; fin_cases i <;> rfl

/-- Symmetry `dirOpB 2 F α e v = dirOpB 2 F α v e` when `F` is `C²` at `α`. -/
theorem dirOpB_two_symm {F : E → E} {α : E} (hF : ContDiffAt ℝ 2 F α) (e v : E) :
    dirOpB 2 F α e v = dirOpB 2 F α v e := by
  rw [dirOpB_two_apply, dirOpB_two_apply, coeffA2_symm hF]

end TaylorOperators

/-! ### Bounded 5-linear error operator `threePointErrorOp5` -/

section ErrorOperator5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma update_vec2 (a b x : E) (i : Fin 2) :
    Function.update (![a, b] : Fin 2 → E) i x = if i = 0 then ![x, b] else ![a, x] := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma update_vec3 (a b c x : E) (i : Fin 3) :
    Function.update (![a, b, c] : Fin 3 → E) i x =
      if i = 0 then ![x, b, c] else if i = 1 then ![a, x, c] else ![a, b, x] := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

theorem norm_coeffA2_pair_le (F : E → E) (α u v : E) :
    ‖coeffA2 F α ![u, v]‖ ≤ ‖coeffA2 F α‖ * ‖u‖ * ‖v‖ := by
  simpa [Fin.prod_univ_two, mul_assoc] using (coeffA2 F α).le_opNorm ![u, v]

theorem norm_coeffA3_triple_le (F : E → E) (α u v w : E) :
    ‖coeffA3 F α ![u, v, w]‖ ≤ ‖coeffA3 F α‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  simpa [Fin.prod_univ_three, mul_assoc] using (coeffA3 F α).le_opNorm ![u, v, w]

private lemma coeffA2_add_left (F : E → E) (α x y b : E) :
    coeffA2 F α ![x + y, b] = coeffA2 F α ![x, b] + coeffA2 F α ![y, b] := by
  simpa [update_vec2] using (coeffA2 F α).map_update_add ![x, b] 0 x y

theorem coeffA2_add_right (F : E → E) (α a x y : E) :
    coeffA2 F α ![a, x + y] = coeffA2 F α ![a, x] + coeffA2 F α ![a, y] := by
  simpa [update_vec2] using (coeffA2 F α).map_update_add ![a, x] 1 x y

private lemma coeffA2_smul_left (F : E → E) (α : E) (c : ℝ) (x b : E) :
    coeffA2 F α ![c • x, b] = c • coeffA2 F α ![x, b] := by
  simpa [update_vec2] using (coeffA2 F α).map_update_smul ![x, b] 0 c x

private lemma coeffA2_smul_right (F : E → E) (α a : E) (c : ℝ) (x : E) :
    coeffA2 F α ![a, c • x] = c • coeffA2 F α ![a, x] := by
  simpa [update_vec2] using (coeffA2 F α).map_update_smul ![a, x] 1 c x

private lemma coeffA3_add_0 (F : E → E) (α x y b c : E) :
    coeffA3 F α ![x + y, b, c] = coeffA3 F α ![x, b, c] + coeffA3 F α ![y, b, c] := by
  simpa [update_vec3] using (coeffA3 F α).map_update_add ![x, b, c] 0 x y

private lemma coeffA3_add_1 (F : E → E) (α a x y c : E) :
    coeffA3 F α ![a, x + y, c] = coeffA3 F α ![a, x, c] + coeffA3 F α ![a, y, c] := by
  simpa [update_vec3] using (coeffA3 F α).map_update_add ![a, x, c] 1 x y

private lemma coeffA3_add_2 (F : E → E) (α a b x y : E) :
    coeffA3 F α ![a, b, x + y] = coeffA3 F α ![a, b, x] + coeffA3 F α ![a, b, y] := by
  simpa [update_vec3] using (coeffA3 F α).map_update_add ![a, b, x] 2 x y

private lemma coeffA3_smul_0 (F : E → E) (α : E) (c : ℝ) (x b d : E) :
    coeffA3 F α ![c • x, b, d] = c • coeffA3 F α ![x, b, d] := by
  simpa [update_vec3] using (coeffA3 F α).map_update_smul ![x, b, d] 0 c x

private lemma coeffA3_smul_1 (F : E → E) (α a : E) (c : ℝ) (x d : E) :
    coeffA3 F α ![a, c • x, d] = c • coeffA3 F α ![a, x, d] := by
  simpa [update_vec3] using (coeffA3 F α).map_update_smul ![a, x, d] 1 c x

private lemma coeffA3_smul_2 (F : E → E) (α a b : E) (c : ℝ) (x : E) :
    coeffA3 F α ![a, b, c • x] = c • coeffA3 F α ![a, b, x] := by
  simpa [update_vec3] using (coeffA3 F α).map_update_smul ![a, b, x] 2 c x

/-- Bounded trilinear operator `(u, v, w) ↦ (2⁻¹ : ℝ) • A₃(u, v, w) + A₂(A₂(u, v), w)`
governing the leading `O(‖e‖³)` term `z₃(e)` of the third stage `z - α`. -/
noncomputable def threePointInnerOp3 (F : E → E) (α : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) E :=
  MultilinearMap.mkContinuous
    { toFun := fun m ↦
        (2⁻¹ : ℝ) • coeffA3 F α ![m 0, m 1, m 2] + coeffA2 F α ![coeffA2 F α ![m 0, m 1], m 2]
      map_update_add' := fun m i x y ↦ by
        cases Subsingleton.elim ‹DecidableEq (Fin 3)› inferInstance
        have h02 : (0 : Fin 3) ≠ 2 := fun h ↦ by cases h
        have h12 : (1 : Fin 3) ≠ 2 := fun h ↦ by cases h
        fin_cases i
        · simp only [Function.update, dite_true, dite_false, Fin.zero_eta,
            one_ne_zero, h02.symm, coeffA3_add_0, coeffA2_add_left,
            smul_add]; abel
        · simp only [Function.update, dite_true, dite_false, Fin.mk_one,
            zero_ne_one, h12.symm, coeffA3_add_1, coeffA2_add_left,
            coeffA2_add_right, smul_add]; abel
        · simp only [Function.update, dite_true, dite_false,
            Fin.reduceFinMk, h02, h12, coeffA3_add_2, coeffA2_add_right, smul_add]; abel
      map_update_smul' := fun m i c x ↦ by
        cases Subsingleton.elim ‹DecidableEq (Fin 3)› inferInstance
        have h02 : (0 : Fin 3) ≠ 2 := fun h ↦ by cases h
        have h12 : (1 : Fin 3) ≠ 2 := fun h ↦ by cases h
        fin_cases i
        · simp only [Function.update, dite_true, dite_false, Fin.zero_eta,
            one_ne_zero, h02.symm, coeffA3_smul_0, coeffA2_smul_left,
            smul_add, smul_comm (2⁻¹ : ℝ) c, RingHom.id_apply]
        · simp only [Function.update, dite_true, dite_false, Fin.mk_one,
            zero_ne_one, h12.symm, coeffA3_smul_1, coeffA2_smul_left,
            coeffA2_smul_right, smul_add, smul_comm (2⁻¹ : ℝ) c, RingHom.id_apply]
        · simp only [Function.update, dite_true, dite_false,
            Fin.reduceFinMk, h02, h12, coeffA3_smul_2, coeffA2_smul_right, smul_add,
            smul_comm (2⁻¹ : ℝ) c, RingHom.id_apply] }
    ((2⁻¹ : ℝ) * ‖coeffA3 F α‖ + ‖coeffA2 F α‖ ^ 2) fun m ↦ by
      have h3 := norm_coeffA3_triple_le F α (m 0) (m 1) (m 2)
      have h2a := norm_coeffA2_pair_le F α (m 0) (m 1)
      have h2b := norm_coeffA2_pair_le F α (coeffA2 F α ![m 0, m 1]) (m 2)
      simp only [Fin.prod_univ_three, ← mul_assoc]
      calc ‖(2⁻¹ : ℝ) • coeffA3 F α ![m 0, m 1, m 2] +
              coeffA2 F α ![coeffA2 F α ![m 0, m 1], m 2]‖
          ≤ (2⁻¹ : ℝ) * ‖coeffA3 F α ![m 0, m 1, m 2]‖ +
              ‖coeffA2 F α ![coeffA2 F α ![m 0, m 1], m 2]‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
        _ ≤ (2⁻¹ : ℝ) * (‖coeffA3 F α‖ * ‖m 0‖ * ‖m 1‖ * ‖m 2‖) +
              ‖coeffA2 F α‖ * (‖coeffA2 F α‖ * ‖m 0‖ * ‖m 1‖) * ‖m 2‖ := by
            gcongr; exact h2b.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2a (norm_nonneg _)) (norm_nonneg _))
        _ ≤ ((2⁻¹ : ℝ) * ‖coeffA3 F α‖ + ‖coeffA2 F α‖ ^ 2) * ‖m 0‖ * ‖m 1‖ * ‖m 2‖ := by
            ring_nf; exact le_rfl

/-- Evaluation formula for `threePointInnerOp3`. -/
@[simp]
theorem threePointInnerOp3_apply (F : E → E) (α : E) (m : Fin 3 → E) :
    threePointInnerOp3 F α m =
      (2⁻¹ : ℝ) • coeffA3 F α ![m 0, m 1, m 2] +
        coeffA2 F α ![coeffA2 F α ![m 0, m 1], m 2] := by
  simp [threePointInnerOp3]

private lemma innerOp3_add_0 (F : E → E) (α x y b c : E) :
    threePointInnerOp3 F α ![x + y, b, c] =
      threePointInnerOp3 F α ![x, b, c] + threePointInnerOp3 F α ![y, b, c] := by
  simpa [update_vec3] using (threePointInnerOp3 F α).map_update_add ![x, b, c] 0 x y

private lemma innerOp3_add_1 (F : E → E) (α a x y c : E) :
    threePointInnerOp3 F α ![a, x + y, c] =
      threePointInnerOp3 F α ![a, x, c] + threePointInnerOp3 F α ![a, y, c] := by
  simpa [update_vec3] using (threePointInnerOp3 F α).map_update_add ![a, x, c] 1 x y

private lemma innerOp3_add_2 (F : E → E) (α a b x y : E) :
    threePointInnerOp3 F α ![a, b, x + y] =
      threePointInnerOp3 F α ![a, b, x] + threePointInnerOp3 F α ![a, b, y] := by
  simpa [update_vec3] using (threePointInnerOp3 F α).map_update_add ![a, b, x] 2 x y

private lemma innerOp3_smul_0 (F : E → E) (α : E) (c : ℝ) (x b d : E) :
    threePointInnerOp3 F α ![c • x, b, d] = c • threePointInnerOp3 F α ![x, b, d] := by
  simpa [update_vec3] using (threePointInnerOp3 F α).map_update_smul ![x, b, d] 0 c x

private lemma innerOp3_smul_1 (F : E → E) (α a : E) (c : ℝ) (x d : E) :
    threePointInnerOp3 F α ![a, c • x, d] = c • threePointInnerOp3 F α ![a, x, d] := by
  simpa [update_vec3] using (threePointInnerOp3 F α).map_update_smul ![a, x, d] 1 c x

private lemma innerOp3_smul_2 (F : E → E) (α a b : E) (c : ℝ) (x : E) :
    threePointInnerOp3 F α ![a, b, c • x] = c • threePointInnerOp3 F α ![a, b, x] := by
  simpa [update_vec3] using (threePointInnerOp3 F α).map_update_smul ![a, b, x] 2 c x

/-- Bounded 5-linear error operator governing the `O(‖e‖⁵)` leading error of the multivariate
three-point method `threePointStep` at a simple root `α`. -/
noncomputable def threePointErrorOp5 (F : E → E) (α : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 5 ↦ E) E :=
  MultilinearMap.mkContinuous
    { toFun := fun m ↦
        2 • coeffA2 F α ![threePointInnerOp3 F α ![m 0, m 1, m 2], coeffA2 F α ![m 3, m 4]] -
          2 • coeffA2 F α ![coeffA2 F α ![threePointInnerOp3 F α ![m 0, m 1, m 2], m 3], m 4]
      map_update_add' := fun m i x y ↦ by
        cases Subsingleton.elim ‹DecidableEq (Fin 5)› inferInstance
        have h02 : (0 : Fin 5) ≠ 2 := fun h ↦ by cases h
        have h03 : (0 : Fin 5) ≠ 3 := fun h ↦ by cases h
        have h04 : (0 : Fin 5) ≠ 4 := fun h ↦ by cases h
        have h12 : (1 : Fin 5) ≠ 2 := fun h ↦ by cases h
        have h13 : (1 : Fin 5) ≠ 3 := fun h ↦ by cases h
        have h14 : (1 : Fin 5) ≠ 4 := fun h ↦ by cases h
        have h23 : (2 : Fin 5) ≠ 3 := fun h ↦ by cases h
        have h24 : (2 : Fin 5) ≠ 4 := fun h ↦ by cases h
        have h34 : (3 : Fin 5) ≠ 4 := fun h ↦ by cases h
        fin_cases i
        · simp only [Function.update, dite_true, dite_false, Fin.zero_eta,
            one_ne_zero, h02.symm, h03.symm, h04.symm, innerOp3_add_0,
            coeffA2_add_left, smul_add]; abel
        · simp only [Function.update, dite_true, dite_false, Fin.mk_one,
            zero_ne_one, h12.symm, h13.symm, h14.symm, innerOp3_add_1,
            coeffA2_add_left, smul_add]; abel
        · simp only [Function.update, dite_true, dite_false,
            Fin.reduceFinMk, h02, h12, h23.symm, h24.symm, innerOp3_add_2,
            coeffA2_add_left, smul_add]; abel
        · simp only [Function.update, dite_true, dite_false,
            Fin.reduceFinMk, h03, h13, h23, h34.symm, coeffA2_add_left, coeffA2_add_right,
            smul_add]; abel
        · simp only [Function.update, dite_true, dite_false,
            Fin.reduceFinMk, h04, h14, h24, h34, coeffA2_add_right, smul_add]; abel
      map_update_smul' := fun m i c x ↦ by
        cases Subsingleton.elim ‹DecidableEq (Fin 5)› inferInstance
        have h02 : (0 : Fin 5) ≠ 2 := fun h ↦ by cases h
        have h03 : (0 : Fin 5) ≠ 3 := fun h ↦ by cases h
        have h04 : (0 : Fin 5) ≠ 4 := fun h ↦ by cases h
        have h12 : (1 : Fin 5) ≠ 2 := fun h ↦ by cases h
        have h13 : (1 : Fin 5) ≠ 3 := fun h ↦ by cases h
        have h14 : (1 : Fin 5) ≠ 4 := fun h ↦ by cases h
        have h23 : (2 : Fin 5) ≠ 3 := fun h ↦ by cases h
        have h24 : (2 : Fin 5) ≠ 4 := fun h ↦ by cases h
        have h34 : (3 : Fin 5) ≠ 4 := fun h ↦ by cases h
        fin_cases i
        · simp only [Function.update, dite_true, dite_false, Fin.zero_eta,
            one_ne_zero, h02.symm, h03.symm, h04.symm, innerOp3_smul_0,
            coeffA2_smul_left, smul_sub, smul_comm (2 : ℕ) c, RingHom.id_apply]
        · simp only [Function.update, dite_true, dite_false, Fin.mk_one,
            zero_ne_one, h12.symm, h13.symm, h14.symm, innerOp3_smul_1,
            coeffA2_smul_left, smul_sub, smul_comm (2 : ℕ) c, RingHom.id_apply]
        · simp only [Function.update, dite_true, dite_false,
            Fin.reduceFinMk, h02, h12, h23.symm, h24.symm, innerOp3_smul_2,
            coeffA2_smul_left, smul_sub, smul_comm (2 : ℕ) c, RingHom.id_apply]
        · simp only [Function.update, dite_true, dite_false,
            Fin.reduceFinMk, h03, h13, h23, h34.symm, coeffA2_smul_left, coeffA2_smul_right,
            smul_sub, smul_comm (2 : ℕ) c, RingHom.id_apply]
        · simp only [Function.update, dite_true, dite_false,
            Fin.reduceFinMk, h04, h14, h24, h34, coeffA2_smul_right, smul_sub,
            smul_comm (2 : ℕ) c, RingHom.id_apply] }
    (4 * ‖coeffA2 F α‖ ^ 2 * ‖threePointInnerOp3 F α‖) fun m ↦ by
      have hz' : ‖threePointInnerOp3 F α ![m 0, m 1, m 2]‖ ≤
          ‖threePointInnerOp3 F α‖ * ‖m 0‖ * ‖m 1‖ * ‖m 2‖ := by
        simpa [Fin.prod_univ_three, mul_assoc] using
          (threePointInnerOp3 F α).le_opNorm ![m 0, m 1, m 2]
      have h34 := norm_coeffA2_pair_le F α (m 3) (m 4)
      have ht1 := norm_coeffA2_pair_le F α
        (threePointInnerOp3 F α ![m 0, m 1, m 2]) (coeffA2 F α ![m 3, m 4])
      have ht2a := norm_coeffA2_pair_le F α (threePointInnerOp3 F α ![m 0, m 1, m 2]) (m 3)
      have ht2b := norm_coeffA2_pair_le F α
        (coeffA2 F α ![threePointInnerOp3 F α ![m 0, m 1, m 2], m 3]) (m 4)
      simp only [Fin.prod_univ_five, ← mul_assoc]
      have hb1 : ‖coeffA2 F α ![threePointInnerOp3 F α ![m 0, m 1, m 2], coeffA2 F α ![m 3, m 4]]‖ ≤
          ‖coeffA2 F α‖ ^ 2 * ‖threePointInnerOp3 F α‖ *
            ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * ‖m 3‖ * ‖m 4‖ :=
        ht1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)) h34
          (norm_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl))
      have hb2 : ‖coeffA2 F α ![coeffA2 F α ![threePointInnerOp3 F α ![m 0, m 1, m 2], m 3], m 4]‖ ≤
          ‖coeffA2 F α‖ ^ 2 * ‖threePointInnerOp3 F α‖ *
            ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * ‖m 3‖ * ‖m 4‖ :=
        ht2b.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ht2a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz'
            (norm_nonneg _)) (norm_nonneg _))) (norm_nonneg _)) (norm_nonneg _)).trans
          (by ring_nf; exact le_rfl))
      have h1 : ‖(2 : ℕ) • coeffA2 F α ![threePointInnerOp3 F α ![m 0, m 1, m 2],
          coeffA2 F α ![m 3, m 4]]‖ ≤ 2 * (‖coeffA2 F α‖ ^ 2 * ‖threePointInnerOp3 F α‖ *
            ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * ‖m 3‖ * ‖m 4‖) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hb1 (by positivity)
      have h2 : ‖(2 : ℕ) • coeffA2 F α ![coeffA2 F α ![threePointInnerOp3 F α ![m 0, m 1, m 2],
          m 3], m 4]‖ ≤ 2 * (‖coeffA2 F α‖ ^ 2 * ‖threePointInnerOp3 F α‖ *
            ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * ‖m 3‖ * ‖m 4‖) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hb2 (by positivity)
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (by ring_nf; exact le_rfl))

/-- Evaluation formula for `threePointErrorOp5`. -/
@[simp]
theorem threePointErrorOp5_apply (F : E → E) (α : E) (m : Fin 5 → E) :
    threePointErrorOp5 F α m =
      2 • coeffA2 F α ![threePointInnerOp3 F α ![m 0, m 1, m 2], coeffA2 F α ![m 3, m 4]] -
        2 • coeffA2 F α ![coeffA2 F α ![threePointInnerOp3 F α ![m 0, m 1, m 2], m 3], m 4] := by
  simp [threePointErrorOp5]

/-- Diagonal evaluation of `threePointErrorOp5 F α` on `(e, e, e, e, e)`. -/
theorem threePointErrorOp5_diagonal (F : E → E) (α e : E) :
    threePointErrorOp5 F α (fun _ ↦ e) =
      let z₃ := (2⁻¹ : ℝ) • coeffA3 F α ![e, e, e] + coeffA2 F α ![coeffA2 F α ![e, e], e]
      2 • coeffA2 F α ![z₃, coeffA2 F α ![e, e]] -
        2 • coeffA2 F α ![coeffA2 F α ![z₃, e], e] := by
  simp [threePointErrorOp5, threePointInnerOp3]

end ErrorOperator5

end Papers.arxiv_2601_15323
