module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somphong Jitman and Wannarut Rungrottheera,
   "Explicit Determinants of Homogeneous Polynomial Evaluation Matrices and Applications",
   arXiv:2601.17626 (v1), https://arxiv.org/abs/2601.17626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2601_17626.SumForm

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

/-!
# Schwartz–Zippel Bounds and Finite-Field Nonvanishing for Sum-Form Evaluation Matrices

This module formalizes Section 3.3 (and its accompanying finite-field counterexample and
intended-domain witness) of Somphong Jitman and Wannarut Rungrottheera, *Explicit Determinants of
Homogeneous Polynomial Evaluation Matrices and Applications* (`arXiv:2601.17626v1`):

1. **Schwartz–Zippel lemma (Lemma 3.4)**:
   counting form `Papers.arxiv_2601_17626.card_piFinset_eval_eq_zero_div_le` and uniform
   measure forms `Papers.arxiv_2601_17626.measureReal_uniformOfFinset_eval_eq_zero_le` and
   `Papers.arxiv_2601_17626.measureReal_uniformOfFinset_eval_eq_zero_le_totalDegree`.
2. **Generic determinant polynomial and Cauchy–Binet nonvanishing**:
   `Papers.arxiv_2601_17626.sumOfAddPow`, `Papers.arxiv_2601_17626.evalMatrixDetPoly`,
   degree bound `Papers.arxiv_2601_17626.totalDegree_evalMatrixDetPoly_le` ($\le n k$), and
   alternant-monomial nonvanishing
   `Papers.arxiv_2601_17626.evalMatrixDetPoly_toSumForm_ne_zero`.
3. **Finite-field singular-evaluation bounds and counterexample (Proposition 3.5)**:
   sharp bounds (`Nat.card`, `Fintype.card`, product uniform measure, `IndepFun` / `HasLaw`,
   `ringChar`, and unconditional `ZMod p` for all $n \le k + 1$), the characteristic-$2$
   counterexample `Papers.arxiv_2601_17626.sumOfAddPow_galoisField_eight_counterexample` over
   `GaloisField 2 3`, and the non-vacuity witness
   `Papers.arxiv_2601_17626.sumOfAddPow_zmod_seven_witness` over `ZMod 7`.

## Main declarations

* `Papers.arxiv_2601_17626.card_piFinset_eval_eq_zero_div_le`,
  `Papers.arxiv_2601_17626.measureReal_uniformOfFinset_eval_eq_zero_le`,
  `Papers.arxiv_2601_17626.measureReal_uniformOfFinset_eval_eq_zero_le_totalDegree`
* `Papers.arxiv_2601_17626.sumOfAddPow`, `Papers.arxiv_2601_17626.sumOfAddPow_def`,
  `Papers.arxiv_2601_17626.eval_sumOfAddPow`,
  `Papers.arxiv_2601_17626.evalMatrix_sumOfAddPow_apply`,
  `Papers.arxiv_2601_17626.sumOfAddPow_eq_toSumForm`
* `Papers.arxiv_2601_17626.evalMatrixDetPoly`, `Papers.arxiv_2601_17626.evalMatrixDetPoly_def`,
  `Papers.arxiv_2601_17626.eval_evalMatrixDetPoly`,
  `Papers.arxiv_2601_17626.totalDegree_evalMatrixDetPoly_le`,
  `Papers.arxiv_2601_17626.evalMatrixDetPoly_toSumForm_ne_zero`
* `Papers.arxiv_2601_17626.natCard_det_evalMatrix_sumOfAddPow_eq_zero_div_le`,
  `Papers.arxiv_2601_17626.card_det_evalMatrix_sumOfAddPow_eq_zero_div_le`,
  `Papers.arxiv_2601_17626.measureReal_prod_uniformOfFinset_det_evalMatrix_sumOfAddPow_le`,
  `measureReal_prod_uniformOfFinset_det_evalMatrix_sumOfAddPow_le_of_lt_ringChar`,
  `Papers.arxiv_2601_17626.measureReal_det_evalMatrix_sumOfAddPow_le_of_indepFun`,
  `Papers.arxiv_2601_17626.natCard_det_evalMatrix_sumOfAddPow_zmod_le`
* `Papers.arxiv_2601_17626.sumOfAddPow_galoisField_eight_counterexample`,
  `Papers.arxiv_2601_17626.sumOfAddPow_zmod_seven_witness`

## Source correspondence

* Section 3.3 (lines 751–800):
  - Lemma 3.4 (`\label{lem:SZ}`, lines 757–763):
    `Papers.arxiv_2601_17626.card_piFinset_eval_eq_zero_div_le`,
    `Papers.arxiv_2601_17626.measureReal_uniformOfFinset_eval_eq_zero_le`,
    `Papers.arxiv_2601_17626.measureReal_uniformOfFinset_eval_eq_zero_le_totalDegree`
  - Proposition 3.5 (`\label{prop:FF-nonvanish}`, lines 768–798):
    `Papers.arxiv_2601_17626.sumOfAddPow`, `Papers.arxiv_2601_17626.evalMatrixDetPoly`,
    `Papers.arxiv_2601_17626.natCard_det_evalMatrix_sumOfAddPow_eq_zero_div_le`,
    `Papers.arxiv_2601_17626.card_det_evalMatrix_sumOfAddPow_eq_zero_div_le`,
    `Papers.arxiv_2601_17626.measureReal_prod_uniformOfFinset_det_evalMatrix_sumOfAddPow_le`,
    `Papers.arxiv_2601_17626.measureReal_det_evalMatrix_sumOfAddPow_le_of_indepFun`,
    `measureReal_prod_uniformOfFinset_det_evalMatrix_sumOfAddPow_le_of_lt_ringChar`,
    `Papers.arxiv_2601_17626.natCard_det_evalMatrix_sumOfAddPow_zmod_le`,
    `Papers.arxiv_2601_17626.sumOfAddPow_galoisField_eight_counterexample`
* Concrete intended-domain witness:
  `Papers.arxiv_2601_17626.sumOfAddPow_zmod_seven_witness`

## Formalization Notes

* **Section 3.3, Proposition 3.5 (`\label{prop:FF-nonvanish}`, lines 768–798 of
  `arXiv:2601.17626v1`)**: The proof deduces $\det(R C_p) = \alpha_k^n \prod_{i = 0}^k \binom{k}{i}
  \neq 0$ from $\alpha_i \neq 0$ alone (and cites the square factorization for general
  $n \le k + 1$). Over a finite field $\mathbb{F}_q$ of characteristic $p \le k$ with prime-power
  order $q = p^r > n k$, binomial coefficients $\binom{k}{i}$ can vanish in $\mathbb{F}_q$ even
  when all $\alpha_i \neq 0$, making $\det(A_{\mathbf{a}, \mathbf{b}}(p))$ identically zero so that
  $\Pr(\det = 0) = 1 > n k / q$. Specifically, over $\mathbb{F}_8$ (`GaloisField 2 3`) with $k = 2$,
  $n = 3$, and $p(x, y) = 1 + (x + y) + (x + y)^2$, one has $\binom{2}{1} = 0$ in characteristic
  $2$, so $\det(A_{\mathbf{a}, \mathbf{b}}(p)) = 0$ for all $\mathbf{a}, \mathbf{b} \in
  \mathbb{F}_8^3$, giving probability $1 > 6 / 8 = 3 / 4$
  (`Papers.arxiv_2601_17626.sumOfAddPow_galoisField_eight_counterexample`). Adding the condition
  $\forall i < n,\, (\binom{k}{i} : F) \neq 0$ (in particular when $k < \mathrm{char}(F)$, or
  unconditionally over prime fields $\mathbb{F}_p$) yields the stated bound $n k / q$ for all
  $n \le k + 1$ via a Cauchy–Binet and alternant-monomial argument.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2601_17626

/-! ### 1. Schwartz–Zippel lemma (Lemma 3.4) -/

section SchwartzZippel

/-- **Schwartz–Zippel lemma (counting form).** Over an integral domain `R`, for any nonzero
polynomial `p : MvPolynomial (Fin n) R` of total degree at most `d` and any finite subset
`S : Finset R`, the fraction of points in `S ^ n` at which `p` vanishes is at most `d / |S|`. -/
theorem card_piFinset_eval_eq_zero_div_le {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (hd : p.totalDegree ≤ d) (S : Finset R) :
    (({r ∈ Fintype.piFinset fun _ : Fin n ↦ S | MvPolynomial.eval r p = 0}).card : ℝ) /
        ((S.card : ℝ) ^ n) ≤
      (d : ℝ) / S.card := by
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp S
  have hreal :
      (((({r ∈ Fintype.piFinset fun _ : Fin n ↦ S | MvPolynomial.eval r p = 0}).card : ℚ≥0) /
          ((S.card : ℚ≥0) ^ n) : ℚ≥0) : ℝ) ≤
        (((p.totalDegree : ℚ≥0) / (S.card : ℚ≥0) : ℚ≥0) : ℝ) := by
    exact_mod_cast hsz
  push_cast at hreal
  refine hreal.trans ?_
  gcongr

/-- **Schwartz–Zippel lemma (uniform measure form).** Over a measurable integral domain `R` with
measurable singletons, for any nonzero polynomial `p : MvPolynomial (Fin n) R` of total degree at
most `d` and any finite subset `S : Finset R`, the uniform probability on `S ^ n` that `p`
evaluates to zero is at most `d / |S|`. -/
theorem measureReal_uniformOfFinset_eval_eq_zero_le {R : Type*} [CommRing R] [IsDomain R]
    [MeasurableSpace R] [MeasurableSingletonClass R] {n d : ℕ} {p : MvPolynomial (Fin n) R}
    (hp : p ≠ 0) (hd : p.totalDegree ≤ d) (S : Finset R) :
    (MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ S)).real
        {r : Fin n → R | MvPolynomial.eval r p = 0} ≤
      (d : ℝ) / S.card := by
  classical
  set T : Finset (Fin n → R) := Fintype.piFinset fun _ : Fin n ↦ S
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div]
  simp only [Set.mem_ofPred_eq, ENNReal.toReal_natCast]
  have hcardT : (T.card : ℝ) = (S.card : ℝ) ^ n := by
    simp [T]
  rw [hcardT]
  exact card_piFinset_eval_eq_zero_div_le hp hd S

/-- Specialization of `measureReal_uniformOfFinset_eval_eq_zero_le` with `d = p.totalDegree`. -/
theorem measureReal_uniformOfFinset_eval_eq_zero_le_totalDegree {R : Type*} [CommRing R]
    [IsDomain R] [MeasurableSpace R] [MeasurableSingletonClass R] {n : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Finset R) :
    (MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ S)).real
        {r : Fin n → R | MvPolynomial.eval r p = 0} ≤
      (p.totalDegree : ℝ) / S.card :=
  measureReal_uniformOfFinset_eval_eq_zero_le hp le_rfl S

end SchwartzZippel

/-! ### 2. Sum-form power sums and the generic evaluation determinant polynomial -/

section SumOfAddPowAndDetPoly

/-- The sum-form bivariate polynomial $p(x, y) = \sum_{i = 0}^k \alpha_i (x + y)^i$ synthesized
from its univariate power-sum coefficients `α : Fin (k + 1) → R`. -/
noncomputable def sumOfAddPow {R : Type*} [CommSemiring R] {k : ℕ} (α : Fin (k + 1) → R) :
    MvPolynomial (Fin 2) R :=
  ∑ i : Fin (k + 1), MvPolynomial.C (α i) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (i : ℕ)

/-- Definitional unfolding of `sumOfAddPow`. -/
theorem sumOfAddPow_def {R : Type*} [CommSemiring R] {k : ℕ} (α : Fin (k + 1) → R) :
    sumOfAddPow α =
      ∑ i : Fin (k + 1),
        MvPolynomial.C (α i) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (i : ℕ) := by
  rfl

@[simp, grind =]
theorem eval_sumOfAddPow {R : Type*} [CommSemiring R] {k : ℕ} (α : Fin (k + 1) → R) (x y : R) :
    MvPolynomial.eval ![x, y] (sumOfAddPow α) =
      ∑ i : Fin (k + 1), α i * (x + y) ^ (i : ℕ) := by
  rw [sumOfAddPow_def, map_sum]
  simp

@[grind =]
theorem evalMatrix_sumOfAddPow_apply {R : Type*} [CommSemiring R] {k n : ℕ} (α : Fin (k + 1) → R)
    (a b : Fin n → R) (r s : Fin n) :
    evalMatrix (sumOfAddPow α) a b r s =
      ∑ i : Fin (k + 1), α i * (a r + b s) ^ (i : ℕ) := by
  rw [evalMatrix_apply, eval_sumOfAddPow]

/-- `sumOfAddPow α` coincides with `toSumForm` applied to the univariate polynomial
`∑ i : Fin (k + 1), Polynomial.C (α i) * Polynomial.X ^ (i : ℕ)`. -/
theorem sumOfAddPow_eq_toSumForm {R : Type*} [CommSemiring R] {k : ℕ} (α : Fin (k + 1) → R) :
    sumOfAddPow α = toSumForm (∑ i : Fin (k + 1), Polynomial.C (α i) * Polynomial.X ^ (i : ℕ)) := by
  rw [sumOfAddPow_def, toSumForm_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- The generic $2n$-variable polynomial in `MvPolynomial (Fin n ⊕ Fin n) R` representing the
determinant $\det([p(x_r, y_s)]_{r, s = 1}^n)$ of the `n × n` evaluation matrix of `p`. -/
noncomputable def evalMatrixDetPoly {R : Type*} [CommRing R] (n : ℕ) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin n ⊕ Fin n) R :=
  (evalMatrix (MvPolynomial.map MvPolynomial.C p)
    (fun r ↦ MvPolynomial.X (Sum.inl r)) (fun s ↦ MvPolynomial.X (Sum.inr s))).det

/-- Definitional unfolding of `evalMatrixDetPoly`. -/
theorem evalMatrixDetPoly_def {R : Type*} [CommRing R] (n : ℕ) (p : MvPolynomial (Fin 2) R) :
    evalMatrixDetPoly n p =
      (evalMatrix (MvPolynomial.map MvPolynomial.C p)
        (fun r ↦ MvPolynomial.X (Sum.inl r)) (fun s ↦ MvPolynomial.X (Sum.inr s))).det := by
  rfl

private lemma eval_map_C_X_pair {R : Type*} [CommSemiring R] {σ : Type*} (u v : σ)
    (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval ![MvPolynomial.X u, MvPolynomial.X v] (MvPolynomial.map MvPolynomial.C p) =
      MvPolynomial.rename ![u, v] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => fin_cases j <;> simp [hp]

@[simp, grind =]
theorem eval_evalMatrixDetPoly {R : Type*} [CommRing R] {n : ℕ} (p : MvPolynomial (Fin 2) R)
    (a b : Fin n → R) :
    MvPolynomial.eval (Sum.elim a b) (evalMatrixDetPoly n p) =
      (evalMatrix p a b).det := by
  rw [evalMatrixDetPoly_def, RingHom.map_det]
  congr 1
  ext r s
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, evalMatrix_apply,
    evalMatrix_apply, eval_map_C_X_pair, MvPolynomial.eval_rename]
  have hf : Sum.elim a b ∘ ![Sum.inl r, Sum.inr s] = ![a r, b s] := by
    ext j
    fin_cases j <;> rfl
  rw [hf]

/-- If `p : MvPolynomial (Fin 2) R` has total degree at most `k`, then `evalMatrixDetPoly n p` has
total degree at most `n * k`. -/
theorem totalDegree_evalMatrixDetPoly_le {R : Type*} [CommRing R] {n k : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.totalDegree ≤ k) :
    (evalMatrixDetPoly n p).totalDegree ≤ n * k := by
  rw [evalMatrixDetPoly_def, Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  rw [Units.smul_def]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans
    ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  calc
    (∑ i : Fin n,
        (evalMatrix (MvPolynomial.map MvPolynomial.C p)
          (fun r ↦ MvPolynomial.X (Sum.inl r))
          (fun s ↦ MvPolynomial.X (Sum.inr s)) (σ i) i).totalDegree)
      ≤ ∑ _i : Fin n, k := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [evalMatrix_apply, eval_map_C_X_pair]
        exact (MvPolynomial.totalDegree_rename_le _ _).trans hp
    _ = n * k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma eq_initOrderEmb_of_perm {n k : ℕ} (hn : n ≤ k + 1) {I : Fin n ↪o Fin (k + 1)}
    {τ : Equiv.Perm (Fin n)}
    (hτ : (⇑(Finsupp.equivFunOnFinite.symm (fun u : Fin n ↦ (u : ℕ))) ∘ ⇑τ) =
      fun u : Fin n ↦ (I u : ℕ)) :
    I = initOrderEmb hn := by
  have hval : ∀ u : Fin n, (τ u : ℕ) = (I u : ℕ) := fun u ↦ by simpa using congr_fun hτ u
  let iso : Fin n ≃o Fin n :=
    { toEquiv := τ
      map_rel_iff' := fun {u v} ↦ by
        change τ u ≤ τ v ↔ u ≤ v
        rw [← Fin.val_fin_le, hval, hval, Fin.val_fin_le, I.le_iff_le] }
  have hiso : iso = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  ext u
  have hu : τ u = u := congr_arg (fun e : Fin n ≃o Fin n ↦ e u) hiso
  rw [← hval u, hu, coe_initOrderEmb_val]

private lemma eq_tailOrderEmb_of_perm {n k : ℕ} (hn : n ≤ k + 1) {J : Fin n ↪o Fin (k + 1)}
    {τ : Equiv.Perm (Fin n)}
    (hτ : (⇑(Finsupp.equivFunOnFinite.symm (fun v : Fin n ↦ k + 1 - n + (v : ℕ))) ∘ ⇑τ) =
      fun v : Fin n ↦ (J v : ℕ)) :
    J = tailOrderEmb hn := by
  have hval : ∀ v : Fin n, k + 1 - n + (τ v : ℕ) = (J v : ℕ) := fun v ↦ by
    simpa using congr_fun hτ v
  let iso : Fin n ≃o Fin n :=
    { toEquiv := τ
      map_rel_iff' := fun {u v} ↦ by
        change τ u ≤ τ v ↔ u ≤ v
        have hiff : k + 1 - n + (τ u : ℕ) ≤ k + 1 - n + (τ v : ℕ) ↔ (τ u : ℕ) ≤ (τ v : ℕ) := by
          omega
        rw [← Fin.val_fin_le, ← hiff, hval, hval, Fin.val_fin_le, J.le_iff_le] }
  have hiso : iso = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  ext v
  have hv : τ v = v := congr_arg (fun e : Fin n ≃o Fin n ↦ e v) hiso
  rw [← hval v, hv, coe_tailOrderEmb_val]

private lemma evalMatrixDetPoly_toSumForm_eq_sum_orderEmb {R : Type*} [CommRing R] {n k : ℕ}
    {f : R[X]} (hf : f.natDegree ≤ k) :
    evalMatrixDetPoly n (toSumForm f) =
      ∑ J : Fin n ↪o Fin (k + 1), ∑ I : Fin n ↪o Fin (k + 1),
        MvPolynomial.C (((sumFormCoreMatrix k f).submatrix I J).det) *
          (MvPolynomial.rename Sum.inl (TauCeti.alternant (Fin n) R (fun u ↦ (I u : ℕ))) *
            MvPolynomial.rename Sum.inr (TauCeti.alternant (Fin n) R (fun v ↦ (J v : ℕ)))) := by
  let S := MvPolynomial (Fin n ⊕ Fin n) R
  let Xl : Fin n → S := fun r ↦ MvPolynomial.X (Sum.inl r)
  let Xr : Fin n → S := fun s ↦ MvPolynomial.X (Sum.inr s)
  let CS := sumFormCoreMatrix k (f.map (MvPolynomial.C : R →+* S))
  have hfC : (f.map (MvPolynomial.C : R →+* S)).natDegree ≤ k :=
    Polynomial.natDegree_map_le.trans hf
  rw [evalMatrixDetPoly_def, map_toSumForm,
    evalMatrix_toSumForm_eq_ascVandermonde_mul hfC, Matrix.det_mul_eq_sum_fin_orderEmb]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hsubA : (ascVandermonde k Xl * CS).submatrix id J =
      ascVandermonde k Xl * CS.submatrix id J := by ext r v; simp [Matrix.mul_apply]
  have hsubB : ((ascVandermonde k Xr)ᵀ.submatrix J id).det =
      MvPolynomial.rename Sum.inr (TauCeti.alternant (Fin n) R (fun v ↦ (J v : ℕ))) := by
    have htr : (ascVandermonde k Xr)ᵀ.submatrix J id =
        ((ascVandermonde k Xr).submatrix id J)ᵀ := by ext v s; rfl
    rw [htr, Matrix.det_transpose, TauCeti.alternant_def, AlgHom.map_det]
    congr 1; ext s v; simp [Xr]
  rw [hsubA, hsubB, Matrix.det_mul_eq_sum_fin_orderEmb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsubI : ((ascVandermonde k Xl).submatrix id I).det =
      MvPolynomial.rename Sum.inl (TauCeti.alternant (Fin n) R (fun u ↦ (I u : ℕ))) := by
    rw [TauCeti.alternant_def, AlgHom.map_det]; congr 1; ext r u; simp [Xl]
  have hcore : (CS.submatrix I J).det =
      MvPolynomial.C (((sumFormCoreMatrix k f).submatrix I J).det) := by
    dsimp [CS]
    rw [← map_sumFormCoreMatrix (MvPolynomial.C : R →+* S) k f]
    have hm : ((MvPolynomial.C : R →+* S).mapMatrix (sumFormCoreMatrix k f)).submatrix I J =
        (MvPolynomial.C : R →+* S).mapMatrix ((sumFormCoreMatrix k f).submatrix I J) := rfl
    rw [hm, ← RingHom.map_det]
  have hsubIJ : (CS.submatrix id J).submatrix I id = CS.submatrix I J := rfl
  rw [hsubI, hsubIJ, hcore]
  ring

/-- **Generic evaluation-determinant nonvanishing for sum-form polynomials.** Over any commutative
ring `R`, if `n ≤ k + 1`, `f.natDegree ≤ k`, and
`f.coeff k ^ n * ∏ u : Fin n, (k.choose u : R) ≠ 0`, then `evalMatrixDetPoly n (toSumForm f) ≠
  0`. -/
theorem evalMatrixDetPoly_toSumForm_ne_zero {R : Type*} [CommRing R] {n k : ℕ} (hn : n ≤ k + 1)
    {f : R[X]} (hf : f.natDegree ≤ k)
    (h_prod : f.coeff k ^ n * (∏ u : Fin n, (k.choose (u : ℕ) : R)) ≠ 0) :
    evalMatrixDetPoly n (toSumForm f) ≠ 0 := by
  let d₁ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun u : Fin n ↦ (u : ℕ))
  let d₂ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun v : Fin n ↦ k + 1 - n + (v : ℕ))
  intro hzero
  have himg : ((MvPolynomial.sumAlgEquiv R (Fin n) (Fin n)
      (evalMatrixDetPoly n (toSumForm f))).coeff d₁).coeff d₂ = 0 := by rw [hzero]; simp
  rw [evalMatrixDetPoly_toSumForm_eq_sum_orderEmb hf] at himg
  simp only [map_sum, map_mul, MvPolynomial.sumAlgEquiv_C_inl] at himg
  have hrl (P : MvPolynomial (Fin n) R) :
      MvPolynomial.sumAlgEquiv R (Fin n) (Fin n) (MvPolynomial.rename Sum.inl P) =
        MvPolynomial.map MvPolynomial.C P := by
    simpa using AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inl R (Fin n) (Fin n)) P
  have hrr (Q : MvPolynomial (Fin n) R) :
      MvPolynomial.sumAlgEquiv R (Fin n) (Fin n) (MvPolynomial.rename Sum.inr Q) =
        MvPolynomial.C Q := by
    simpa using AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr R (Fin n) (Fin n)) Q
  simp_rw [hrl, hrr, MvPolynomial.coeff_sum] at himg
  have hterm (c : R) (P Q : MvPolynomial (Fin n) R) :
      ((MvPolynomial.C (MvPolynomial.C c) *
          (MvPolynomial.map MvPolynomial.C P * MvPolynomial.C Q)).coeff d₁).coeff d₂ =
        c * P.coeff d₁ * Q.coeff d₂ := by
    have hcomm : MvPolynomial.C (MvPolynomial.C c) *
        (MvPolynomial.map MvPolynomial.C P * MvPolynomial.C Q) =
        MvPolynomial.C (MvPolynomial.C c * Q) * MvPolynomial.map MvPolynomial.C P := by
      rw [MvPolynomial.C_mul]
      ring
    rw [hcomm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm _ (MvPolynomial.C _),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    ring
  simp_rw [hterm] at himg
  let I₀ := initOrderEmb hn
  let J₀ := tailOrderEmb hn
  have hJ_single :
      (∑ J : Fin n ↪o Fin (k + 1), ∑ I : Fin n ↪o Fin (k + 1),
          ((sumFormCoreMatrix k f).submatrix I J).det *
            (TauCeti.alternant (Fin n) R (fun u ↦ (I u : ℕ))).coeff d₁ *
            (TauCeti.alternant (Fin n) R (fun v ↦ (J v : ℕ))).coeff d₂) =
        ((sumFormCoreMatrix k f).submatrix I₀ J₀).det *
          (TauCeti.alternant (Fin n) R (fun u ↦ ((I₀ u) : ℕ))).coeff d₁ *
          (TauCeti.alternant (Fin n) R (fun v ↦ ((J₀ v) : ℕ))).coeff d₂ := by
    rw [Finset.sum_eq_single J₀]
    · rw [Finset.sum_eq_single I₀]
      · intro I _ hIne
        have hc0 : (TauCeti.alternant (Fin n) R (fun u ↦ (I u : ℕ))).coeff d₁ = 0 := by
          rw [TauCeti.coeff_alternant]
          exact Finset.sum_eq_zero fun τ hτ ↦
            False.elim (hIne (eq_initOrderEmb_of_perm hn (Finset.mem_filter.mp hτ).2))
        rw [hc0, mul_zero, zero_mul]
      · simp
    · intro J _ hJne
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      have hc0 : (TauCeti.alternant (Fin n) R (fun v ↦ (J v : ℕ))).coeff d₂ = 0 := by
        rw [TauCeti.coeff_alternant]
        exact Finset.sum_eq_zero fun τ hτ ↦
          False.elim (hJne (eq_tailOrderEmb_of_perm hn (Finset.mem_filter.mp hτ).2))
      rw [hc0, mul_zero]
    · simp
  rw [hJ_single] at himg
  simp only [I₀, J₀, coe_initOrderEmb_val, coe_tailOrderEmb_val] at himg
  have hinj1 : Function.Injective (fun u : Fin n ↦ (u : ℕ)) := Fin.val_injective
  have hinj2 : Function.Injective (fun v : Fin n ↦ k + 1 - n + (v : ℕ)) :=
    fun _ _ h ↦ Fin.ext (by dsimp at h; omega)
  have hc1 : (TauCeti.alternant (Fin n) R (fun u : Fin n ↦ (u : ℕ))).coeff d₁ = 1 := by
    simpa [d₁] using TauCeti.coeff_alternant_of_injective (R := R) hinj1 (1 : Equiv.Perm (Fin n))
  have hc2 :
      (TauCeti.alternant (Fin n) R (fun v : Fin n ↦ k + 1 - n + (v : ℕ))).coeff d₂ = 1 := by
    simpa [d₂] using TauCeti.coeff_alternant_of_injective (R := R) hinj2 (1 : Equiv.Perm (Fin n))
  rw [hc1, hc2, mul_one, mul_one, det_submatrix_init_tail_sumFormCoreMatrix hn hf]
    at himg
  have hmul0 := congr_arg (fun x : R ↦ (-1 : R) ^ n.choose 2 * x) himg
  simp only [mul_zero] at hmul0
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul0
  exact h_prod hmul0

end SumOfAddPowAndDetPoly

/-! ### 3. Finite-field singular-evaluation bounds and counterexample (Proposition 3.5) -/

section FiniteFieldNonvanish

private lemma natDegree_sum_C_mul_X_pow_le {R : Type*} [CommSemiring R] {k : ℕ}
    (α : Fin (k + 1) → R) :
    (∑ i : Fin (k + 1), Polynomial.C (α i) * Polynomial.X ^ (i : ℕ)).natDegree ≤ k := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le (α i) (i : ℕ)).trans (Nat.le_of_lt_succ i.isLt)

private lemma coeff_sum_C_mul_X_pow_top {R : Type*} [CommSemiring R] {k : ℕ}
    (α : Fin (k + 1) → R) :
    (∑ i : Fin (k + 1), Polynomial.C (α i) * Polynomial.X ^ (i : ℕ)).coeff k = α (Fin.last k) := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Fin.last k)]
  · simp
  · intro i _ hne
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
    exact fun h ↦ False.elim (hne (Fin.ext h.symm))
  · simp

private lemma evalMatrixDetPoly_sumOfAddPow_ne_zero {F : Type*} [Field F] {n k : ℕ}
    (hn : n ≤ k + 1) {α : Fin (k + 1) → F} (hαk : α (Fin.last k) ≠ 0)
    (hbinom : ∀ i < n, (k.choose i : F) ≠ 0) :
    evalMatrixDetPoly n (sumOfAddPow α) ≠ 0 := by
  rw [sumOfAddPow_eq_toSumForm]
  refine evalMatrixDetPoly_toSumForm_ne_zero hn (natDegree_sum_C_mul_X_pow_le α) ?_
  rw [coeff_sum_C_mul_X_pow_top]
  refine mul_ne_zero (pow_ne_zero n hαk) ?_
  exact Finset.prod_ne_zero_iff.mpr fun u _ ↦ hbinom (u : ℕ) u.isLt

private lemma totalDegree_sumOfAddPow_le {R : Type*} [CommSemiring R] {k : ℕ}
    (α : Fin (k + 1) → R) :
    (sumOfAddPow α).totalDegree ≤ k := by
  rw [sumOfAddPow_eq_toSumForm]
  exact (totalDegree_toSumForm_le _).trans (natDegree_sum_C_mul_X_pow_le α)

/-- **Finite-field singular-evaluation bound (`Nat.card` form).** Over a finite field `F` of order
`q = Nat.card F`, if `n ≤ k + 1`, `∀ i, α i ≠ 0`, and `∀ i < n, (k.choose i : F) ≠ 0`, then the
proportion of pairs `(a, b) ∈ F^n × F^n` for which `(evalMatrix (sumOfAddPow α) a b).det = 0` is at
most `(n * k) / q`. -/
theorem natCard_det_evalMatrix_sumOfAddPow_eq_zero_div_le {F : Type*} [Field F] [Finite F]
    {n k : ℕ} (hn : n ≤ k + 1) {α : Fin (k + 1) → F} (hα : ∀ i : Fin (k + 1), α i ≠ 0)
    (hbinom : ∀ i < n, (k.choose i : F) ≠ 0) :
    (Nat.card {ab : (Fin n → F) × (Fin n → F) //
        (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} : ℝ) /
      ((Nat.card F : ℝ) ^ n * (Nat.card F : ℝ) ^ n) ≤
      (n * k : ℝ) / Nat.card F := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let Q : MvPolynomial (Fin (n + n)) F :=
    MvPolynomial.renameEquiv F finSumFinEquiv (evalMatrixDetPoly n (sumOfAddPow α))
  have hQ_ne : Q ≠ 0 := by
    simp only [Q, ne_eq, EmbeddingLike.map_eq_zero_iff]
    exact evalMatrixDetPoly_sumOfAddPow_ne_zero hn (hα (Fin.last k)) hbinom
  have hQ_deg : Q.totalDegree ≤ n * k := by
    rw [MvPolynomial.totalDegree_renameEquiv]
    exact totalDegree_evalMatrixDetPoly_le (totalDegree_sumOfAddPow_le α)
  let g : (Fin n → F) × (Fin n → F) ≃ (Fin (n + n) → F) :=
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) F).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl F))
  have heval : ∀ ab : (Fin n → F) × (Fin n → F),
      MvPolynomial.eval (g ab) Q = (evalMatrix (sumOfAddPow α) ab.1 ab.2).det := by
    intro ab
    change MvPolynomial.eval (Sum.elim ab.1 ab.2 ∘ finSumFinEquiv.symm)
      (MvPolynomial.rename finSumFinEquiv (evalMatrixDetPoly n (sumOfAddPow α))) = _
    rw [MvPolynomial.eval_rename]
    have hf : (Sum.elim ab.1 ab.2 ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = Sum.elim ab.1 ab.2 := by
      ext x
      simp
    rw [hf, eval_evalMatrixDetPoly]
  let subEquiv :
      {ab : (Fin n → F) × (Fin n → F) //
        (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} ≃
      {r : Fin (n + n) → F // MvPolynomial.eval r Q = 0} :=
    Equiv.subtypeEquiv g fun ab ↦ by rw [heval ab]
  have hpi :
      (Fintype.piFinset fun _ : Fin (n + n) ↦ (Finset.univ : Finset F)) = Finset.univ := by
    ext r
    simp
  have hcard_num :
      Nat.card {ab : (Fin n → F) × (Fin n → F) //
        (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} =
      ({r ∈ Fintype.piFinset fun _ : Fin (n + n) ↦ (Finset.univ : Finset F) |
        MvPolynomial.eval r Q = 0}).card := by
    rw [Nat.card_congr subEquiv, Nat.card_eq_fintype_card, hpi, ← Fintype.card_subtype]
  have hcard_den :
      (Nat.card F : ℝ) ^ n * (Nat.card F : ℝ) ^ n =
        ((Finset.univ : Finset F).card : ℝ) ^ (n + n) := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ, pow_add]
  rw [hcard_num, hcard_den, Nat.card_eq_fintype_card, ← Finset.card_univ]
  simpa [Nat.cast_mul] using
    card_piFinset_eval_eq_zero_div_le hQ_ne hQ_deg (Finset.univ : Finset F)

/-- **Finite-field singular-evaluation bound (`Fintype.card` form).** Over a finite field `F` with
`[Fintype F]`, if `n ≤ k + 1`, `∀ i, α i ≠ 0`, and `∀ i < n, (k.choose i : F) ≠ 0`, then the
proportion of pairs `(a, b) ∈ F^n × F^n` with `(evalMatrix (sumOfAddPow α) a b).det = 0` is at most
`(n * k) / Fintype.card F`. -/
theorem card_det_evalMatrix_sumOfAddPow_eq_zero_div_le {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hn : n ≤ k + 1) {α : Fin (k + 1) → F} (hα : ∀ i : Fin (k + 1), α i ≠ 0)
    (hbinom : ∀ i < n, (k.choose i : F) ≠ 0) :
    (Nat.card {ab : (Fin n → F) × (Fin n → F) //
        (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} : ℝ) /
      ((Fintype.card F : ℝ) ^ n * (Fintype.card F : ℝ) ^ n) ≤
      (n * k : ℝ) / Fintype.card F := by
  simpa only [Nat.card_eq_fintype_card] using
    natCard_det_evalMatrix_sumOfAddPow_eq_zero_div_le hn hα hbinom

private lemma prod_uniformOfFinset_univ {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] :
    (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset X)).prod
        (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Y)) =
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (X × Y)) := by
  have : MeasureTheory.SigmaFinite
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Y)) := by
    cases isEmpty_or_nonempty Y
    · have hz : MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Y) = 0 := by
        simp [MeasureTheory.Measure.uniformOfFinset]
      rw [hz]
      infer_instance
    · infer_instance
  refine MeasureTheory.Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, MeasureTheory.Measure.prod_prod,
    MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x),
    MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ y),
    Set.singleton_prod_singleton,
    MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ (x, y))]
  simp [ENNReal.mul_inv]

/-- **Finite-field singular-evaluation bound (product uniform measure form).** Over a finite field
`F` with measurable singletons, if `n ≤ k + 1`, `∀ i, α i ≠ 0`, and
`∀ i < n, (k.choose i : F) ≠ 0`, then under independent uniform sampling on `F^n × F^n`, the
probability that `(evalMatrix (sumOfAddPow α) a b).det = 0` is at most
`(n * k) / Fintype.card F`. -/
theorem measureReal_prod_uniformOfFinset_det_evalMatrix_sumOfAddPow_le {F : Type*} [Field F]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] {n k : ℕ} (hn : n ≤ k + 1)
    {α : Fin (k + 1) → F} (hα : ∀ i : Fin (k + 1), α i ≠ 0)
    (hbinom : ∀ i < n, (k.choose i : F) ≠ 0) :
    ((MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → F))).prod
        (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → F)))).real
      {ab : (Fin n → F) × (Fin n → F) |
        (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} ≤
      (n * k : ℝ) / Fintype.card F := by
  classical
  rw [prod_uniformOfFinset_univ, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  simp only [Set.mem_ofPred_eq, ENNReal.toReal_natCast, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  have hnum :
      ((Finset.univ.filter fun ab : (Fin n → F) × (Fin n → F) ↦
        (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0).card : ℝ) =
      (Nat.card {ab : (Fin n → F) × (Fin n → F) //
        (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hnum]
  exact card_det_evalMatrix_sumOfAddPow_eq_zero_div_le hn hα hbinom

private lemma choose_cast_ne_zero_of_char_zero_or_lt_ringChar {F : Type*} [Field F] {k i : ℕ}
    (hchar : ringChar F = 0 ∨ k < ringChar F) (hi : i ≤ k) :
    (k.choose i : F) ≠ 0 := by
  intro hzero
  have hdvd : ringChar F ∣ k.choose i := (ringChar.spec F (k.choose i)).mp hzero
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd
    exact (Nat.choose_pos hi).ne' hdvd
  · have hp : (ringChar F).Prime := by
      have : CharP F (ringChar F) := ringChar.of_eq rfl
      exact CharP.char_prime_of_ne_zero F (by omega)
    have hfac : ringChar F ∣ k.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hi]
      exact (hdvd.mul_right _).mul_right _
    have hle : ringChar F ≤ k := hp.dvd_factorial.mp hfac
    omega

/-- **Characteristic corollary for finite-field nonvanishing.** When `ringChar F = 0` or
`k < ringChar F` and `n ≤ k + 1`, the binomial nonvanishing condition holds automatically, so the
singular probability under independent uniform sampling on `F^n × F^n` is at most
`(n * k) / Fintype.card F`. -/
theorem measureReal_prod_uniformOfFinset_det_evalMatrix_sumOfAddPow_le_of_lt_ringChar {F : Type*}
    [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] {n k : ℕ}
    (hn : n ≤ k + 1) (hchar : ringChar F = 0 ∨ k < ringChar F) {α : Fin (k + 1) → F}
    (hα : ∀ i : Fin (k + 1), α i ≠ 0) :
    ((MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → F))).prod
        (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → F)))).real
      {ab : (Fin n → F) × (Fin n → F) |
        (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} ≤
      (n * k : ℝ) / Fintype.card F :=
  measureReal_prod_uniformOfFinset_det_evalMatrix_sumOfAddPow_le hn hα fun _ hi ↦
    choose_cast_ne_zero_of_char_zero_or_lt_ringChar hchar (by omega)

/-- **Finite-field singular-evaluation bound (`IndepFun` / `HasLaw` form).** Over a finite field `F`
with measurable singletons, if `A, B : Ω → Fin n → F` are independent random vectors each uniformly
distributed on `F^n`, `n ≤ k + 1`, `∀ i, α i ≠ 0`, and `∀ i < n, (k.choose i : F) ≠ 0`, then
`P.real {ω | (evalMatrix (sumOfAddPow α) (A ω) (B ω)).det = 0} ≤ (n * k) / Fintype.card F`. -/
theorem measureReal_det_evalMatrix_sumOfAddPow_le_of_indepFun {Ω F : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] {n k : ℕ} (hn : n ≤ k + 1) {α : Fin (k + 1) → F}
    (hα : ∀ i : Fin (k + 1), α i ≠ 0) (hbinom : ∀ i < n, (k.choose i : F) ≠ 0)
    {A B : Ω → Fin n → F}
    (hA : ProbabilityTheory.HasLaw A (MeasureTheory.Measure.uniformOfFinset Finset.univ) P)
    (hB : ProbabilityTheory.HasLaw B (MeasureTheory.Measure.uniformOfFinset Finset.univ) P)
    (hAB : ProbabilityTheory.IndepFun A B P) :
    P.real {ω | (evalMatrix (sumOfAddPow α) (A ω) (B ω)).det = 0} ≤
      (n * k : ℝ) / Fintype.card F := by
  have : MeasureTheory.IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hprod := hAB.hasLaw_prod hA hB
  have hmeas :
      MeasurableSet {ab : (Fin n → F) × (Fin n → F) |
        (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} :=
    (Set.toFinite _).measurableSet
  rw [hprod.measureReal_eq (p := fun ab : (Fin n → F) × (Fin n → F) ↦
    (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0) hmeas]
  exact measureReal_prod_uniformOfFinset_det_evalMatrix_sumOfAddPow_le hn hα hbinom

/-- **Unconditional prime-field nonvanishing bound over `ZMod p`.** For any prime `p`, integers
`0 ≤ n ≤ k + 1`, and nonzero coefficients `α : Fin (k + 1) → ZMod p`, the proportion of pairs
`(a, b)` in `(ZMod p)^n × (ZMod p)^n` with `(evalMatrix (sumOfAddPow α) a b).det = 0` is
unconditionally at most `(n * k) / p` (when `n = 0`, the empty `0 × 0` determinant is `1 ≠ 0` so
the singular set is empty; when `p ≤ k` and `1 ≤ n`, the bound `(n * k) / p ≥ 1` holds
trivially). -/
theorem natCard_det_evalMatrix_sumOfAddPow_zmod_le {p n k : ℕ} [Fact p.Prime]
    (hn : n ≤ k + 1) {α : Fin (k + 1) → ZMod p} (hα : ∀ i : Fin (k + 1), α i ≠ 0) :
    (Nat.card {ab : (Fin n → ZMod p) × (Fin n → ZMod p) //
        (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} : ℝ) /
      ((Fintype.card (ZMod p) : ℝ) ^ n * (Fintype.card (ZMod p) : ℝ) ^ n) ≤
      (n * k : ℝ) / Fintype.card (ZMod p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hemp :
        IsEmpty {ab : (Fin 0 → ZMod p) × (Fin 0 → ZMod p) //
          (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} := by
      refine ⟨fun ⟨ab, hab⟩ ↦ ?_⟩
      rw [Matrix.det_isEmpty] at hab
      exact one_ne_zero hab
    simp
  · by_cases hkp : k < p
    · refine card_det_evalMatrix_sumOfAddPow_eq_zero_div_le hn hα fun i hi ↦ ?_
      refine choose_cast_ne_zero_of_char_zero_or_lt_ringChar (Or.inr ?_) (by omega)
      rwa [ZMod.ringChar_zmod_n]
    · push Not at hkp
      have hp_pos : (0 : ℝ) < Fintype.card (ZMod p) := by
        rw [ZMod.card]
        exact Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hlhs :
          (Nat.card {ab : (Fin n → ZMod p) × (Fin n → ZMod p) //
              (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} : ℝ) /
            ((Fintype.card (ZMod p) : ℝ) ^ n * (Fintype.card (ZMod p) : ℝ) ^ n) ≤ 1 := by
        refine div_le_one_of_le₀ ?_ (by positivity)
        have hsub :
            Nat.card {ab : (Fin n → ZMod p) × (Fin n → ZMod p) //
                (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} ≤
              Nat.card ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        have htot :
            (Nat.card ((Fin n → ZMod p) × (Fin n → ZMod p)) : ℝ) =
              (Fintype.card (ZMod p) : ℝ) ^ n * (Fintype.card (ZMod p) : ℝ) ^ n := by
          rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
            Nat.cast_mul, Nat.cast_pow]
        rw [← htot]
        exact_mod_cast hsub
      have hrhs : (1 : ℝ) ≤ (n * k : ℝ) / Fintype.card (ZMod p) := by
        rw [one_le_div hp_pos, ZMod.card]
        have hnk : p ≤ n * k :=
          calc
            p ≤ 1 * k := by omega
            _ ≤ n * k := Nat.mul_le_mul_right k hn_pos
        exact_mod_cast hnk
      exact hlhs.trans hrhs

/-- **Counterexample on $\mathbb{F}_8$ (`GaloisField 2 3`) when the binomial condition is
omitted.** For $q = 8$, $k = 2$, $n = 3$, and all-one coefficients $\alpha_0 = \alpha_1 = \alpha_2
= 1 \neq 0$ in `GaloisField 2 3`, every assumption of the un-repaired finite-field statement holds
(`Nat.card = 8`, `3 ≤ 2 + 1`, `∀ i, α i ≠ 0`), yet `(evalMatrix (sumOfAddPow α) a b).det = 0` for
every `a, b : Fin 3 → GaloisField 2 3`, so the singular probability (both as a `Nat.card` ratio
and under the independent-uniform product measure) equals `1` whereas `n * k / q = 6 / 8 < 1`. -/
theorem sumOfAddPow_galoisField_eight_counterexample :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    let _ : MeasurableSpace (GaloisField 2 3) := ⊤
    let α : Fin 3 → GaloisField 2 3 := fun _ ↦ 1
    Nat.card (GaloisField 2 3) = 8 ∧
      3 ≤ 2 + 1 ∧
      (∀ i : Fin 3, α i ≠ 0) ∧
      (∀ a b : Fin 3 → GaloisField 2 3,
        (evalMatrix (sumOfAddPow α) a b).det = 0) ∧
      (Nat.card {ab : (Fin 3 → GaloisField 2 3) × (Fin 3 → GaloisField 2 3) //
          (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} : ℝ) /
        ((Nat.card (GaloisField 2 3) : ℝ) ^ 3 * (Nat.card (GaloisField 2 3) : ℝ) ^ 3) = 1 ∧
      ((MeasureTheory.Measure.uniformOfFinset
            (Finset.univ : Finset (Fin 3 → GaloisField 2 3))).prod
          (MeasureTheory.Measure.uniformOfFinset
            (Finset.univ : Finset (Fin 3 → GaloisField 2 3)))).real
        {ab : (Fin 3 → GaloisField 2 3) × (Fin 3 → GaloisField 2 3) |
          (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} = 1 ∧
      ((3 * 2 : ℕ) : ℝ) / Nat.card (GaloisField 2 3) < 1 := by
  classical
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  let _ : MeasurableSpace (GaloisField 2 3) := ⊤
  dsimp only
  have hcard : Nat.card (GaloisField 2 3) = 8 := by
    simpa using GaloisField.card 2 3 (by decide)
  have hfcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hdet0 : ∀ a b : Fin 3 → GaloisField 2 3,
      (evalMatrix (sumOfAddPow (fun _ : Fin 3 ↦ (1 : GaloisField 2 3))) a b).det =
        0 := by
    intro a b
    rw [sumOfAddPow_eq_toSumForm,
      evalMatrix_toSumForm_eq_ascVandermonde_mul
        (natDegree_sum_C_mul_X_pow_le (fun _ : Fin 3 ↦ (1 : GaloisField 2 3))) a b,
      Matrix.det_mul, Matrix.det_mul,
      det_sumFormCoreMatrix
        (natDegree_sum_C_mul_X_pow_le (fun _ : Fin 3 ↦ (1 : GaloisField 2 3)))]
    have hprod0 :
        (∏ i : Fin 3, ((2 : ℕ).choose (i : ℕ) : GaloisField 2 3)) = 0 := by
      rw [Fin.prod_univ_three]
      have htwo : (2 : GaloisField 2 3) = 0 := CharP.ofNat_eq_zero (GaloisField 2 3) 2
      simp [Nat.choose, htwo]
    rw [hprod0, mul_zero, mul_zero, zero_mul]
  refine ⟨hcard, by decide, fun _ ↦ one_ne_zero, hdet0, ?_, ?_, ?_⟩
  · have hequiv :
        {ab : (Fin 3 → GaloisField 2 3) × (Fin 3 → GaloisField 2 3) //
          (evalMatrix
            (sumOfAddPow (fun _ : Fin 3 ↦ (1 : GaloisField 2 3))) ab.1 ab.2).det = 0} ≃
        ((Fin 3 → GaloisField 2 3) × (Fin 3 → GaloisField 2 3)) :=
      Equiv.subtypeUnivEquiv fun ab ↦ hdet0 ab.1 ab.2
    rw [Nat.card_congr hequiv, Nat.card_prod, Nat.card_fun, Nat.card_fin, hcard]
    norm_num
  · rw [prod_uniformOfFinset_univ, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.toReal_div]
    simp only [Set.mem_ofPred_eq, ENNReal.toReal_natCast, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin]
    have hfilter :
        (Finset.univ.filter fun ab : (Fin 3 → GaloisField 2 3) × (Fin 3 → GaloisField 2 3) ↦
          (evalMatrix
            (sumOfAddPow (fun _ : Fin 3 ↦ (1 : GaloisField 2 3))) ab.1 ab.2).det = 0) =
          Finset.univ := by
      ext ab
      simp [hdet0 ab.1 ab.2]
    rw [hfilter, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hfcard]
    norm_num
  · rw [hcard]
    norm_num

end FiniteFieldNonvanish

/-! ### 4. Concrete intended-domain non-vacuity witness -/

section Witness

/-- Concrete finite-field witness over `ZMod 7` ($q = 7, k = 2, n = 3$) with coefficients
`α = ![1, 2, 3]`: all hypotheses of the finite-field singular-evaluation bound hold simultaneously,
yielding the strictly nontrivial bound `6 / 7 < 1`, and the evaluation matrix at
`a = b = ![0, 1, 2]` is nonsingular (`det = 1 ≠ 0`). -/
theorem sumOfAddPow_zmod_seven_witness :
    let α : Fin 3 → ZMod 7 := ![1, 2, 3]
    Fintype.card (ZMod 7) = 7 ∧
      3 ≤ 2 + 1 ∧
      (∀ i : Fin 3, α i ≠ 0) ∧
      (∀ i < 3, ((2 : ℕ).choose i : ZMod 7) ≠ 0) ∧
      (Nat.card {ab : (Fin 3 → ZMod 7) × (Fin 3 → ZMod 7) //
          (evalMatrix (sumOfAddPow α) ab.1 ab.2).det = 0} : ℝ) /
        ((Fintype.card (ZMod 7) : ℝ) ^ 3 * (Fintype.card (ZMod 7) : ℝ) ^ 3) ≤
        ((3 : ℕ) * (2 : ℕ) : ℝ) / Fintype.card (ZMod 7) ∧
      (((3 : ℕ) * (2 : ℕ) : ℝ) / Fintype.card (ZMod 7) = 6 / 7 ∧ (6 / 7 : ℝ) < 1) ∧
      (evalMatrix (sumOfAddPow α) ![(0 : ZMod 7), 1, 2] ![(0 : ZMod 7), 1, 2]).det ≠ 0 := by
  dsimp only
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hα : ∀ i : Fin 3, (![(1 : ZMod 7), 2, 3] i) ≠ 0 := by decide
  have hbinom : ∀ i < 3, ((2 : ℕ).choose i : ZMod 7) ≠ 0 := by decide
  refine ⟨hcard, by decide, hα, hbinom,
    card_det_evalMatrix_sumOfAddPow_eq_zero_div_le (by decide) hα hbinom, ?_, ?_⟩
  · rw [hcard]
    norm_num
  · rw [sumOfAddPow_eq_toSumForm,
      det_evalMatrix_toSumForm_succ_of_natDegree_le
        (natDegree_sum_C_mul_X_pow_le ![(1 : ZMod 7), 2, 3]),
      coeff_sum_C_mul_X_pow_top, Fin.prod_univ_three, prod_Ioi_fin_three]
    decide

end Witness

end Papers.arxiv_2601_17626
