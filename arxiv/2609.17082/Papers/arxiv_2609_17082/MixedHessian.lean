module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17082.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Communication Complexity via Mixed Hessian Rank (§4, §8.2, §8.3, Appendix A)

This module formalizes the mixed-Hessian rank machinery of `arXiv:2609.17082` under standard Lean
axioms:

* **Lemma 4.2 & Appendix A (`lem:comm-matrix`)**:
  `rank_mixedHessianPoly_le_min_of_repr` and `two_mul_rank_mixedHessianPoly_le_polyCommComplexity`.
* **Example 4.3 (`ex:tight-innter-product`)**:
  `mixedHessianPoly_ipPoly`, `rank_mixedHessianPoly_ipPoly`, and `polyCommComplexity_ipPoly`.
* **Lemma 4.4 (`lem:general-rank`)**:
  `rank_mixedHessianPoly_mul_pow_ge` (rank $\ge r - 2$ for $g = p^m h$ when an $r \times r$ minor of
  $\mathsf{H}_{X|Y}(p)$ is not divisible by irreducible $p$).
* **Lemma 8.3 (`lem:full-rank-criteria-fractional`) & Remark 8.4**:
  `det_mixedHessianRat_pow_mul_div_ne_zero` and `rank_mixedHessianRat_pow_mul_div` (fractional
  full-rank criterion $\mathrm{rank}\,\mathsf{H}_{X|Y}(p^m a / b) = n$ for $m \ge 2$, $p \nmid R_p$,
  $p \nmid a$, $p \nmid b$).
* **Lemma 4.5 (`lem:full-rank-criterion`) & Remark 4.6 (`rmk:2n-lb-via-squaring`)**:
  `det_mixedHessianPoly_pow_mul_ne_zero`, `rank_mixedHessianPoly_pow_mul`, and
  `polyCommComplexity_pow_mul_ge_two_mul_n` ($c(p^m h) \ge c((p^m h)^2) \ge 2n$ for $m \ge 1$).
* **Lemma 8.5 (`lem:comm-matrix-rat`)**:
  `rank_mixedHessianRat_le_min_of_repr`, `two_mul_rank_mixedHessianRat_le_ratCommComplexity`, and
  `ratCommComplexity_sq_le`.
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators Matrix
open MvPolynomial

/-! ### Basic polynomial communication complexity bounds and algebraic chain rule (§2.1, §4) -/

/-- Every bipartite polynomial $g \in F[X, Y]$ admits the trivial $(n, n)$-representation in which
Alice sends $X_1, \dots, X_n$ and Bob sends $Y_1, \dots, Y_n$ (`main.tex:110, 460`). -/
noncomputable def trivialPolyEvalRepr {F : Type*} [CommSemiring F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) : PolyEvalRepr g n n :=
  PolyEvalRepr.trivial g

/-- The polynomial evaluation communication complexity $c(g)$ is at most $2n$ (`main.tex:460`). -/
theorem polyCommComplexity_le_two_mul_n {F : Type*} [CommSemiring F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) :
    polyCommComplexity g ≤ 2 * n := by
  rw [two_mul]
  exact polyCommComplexity_le_of_repr (trivialPolyEvalRepr g)

/-- Constant polynomials have communication complexity $0$ (`main.tex:446`). -/
theorem polyCommComplexity_C {F : Type*} [CommSemiring F] {n : ℕ} (c : F) :
    polyCommComplexity (MvPolynomial.C c : MvPolynomial (Fin n ⊕ Fin n) F) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  exact polyCommComplexity_le_of_repr (r₁ := 0) (r₂ := 0)
    { a := Fin.elim0
      b := Fin.elim0
      P := MvPolynomial.C c
      eq_comp := by simp }

/-- Squaring a polynomial does not increase its communication complexity: $c(g^2) \le c(g)$
(Remark 4.6, `main.tex:1324`). -/
theorem polyCommComplexity_sq_le {F : Type*} [CommSemiring F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) :
    polyCommComplexity (g ^ 2) ≤ polyCommComplexity g := by
  rw [le_polyCommComplexity_iff]
  intro r₁ r₂ ⟨rep⟩
  refine polyCommComplexity_le_of_repr ?_
  exact
    { a := rep.a
      b := rep.b
      P := rep.P ^ 2
      eq_comp := by rw [map_pow, ← rep.eq_comp] }

/-- Formal chain rule for `MvPolynomial.pderiv` composed with `MvPolynomial.aeval` on a finite
variable index type. -/
private theorem pderiv_aeval_sum {F σ τ : Type*} [CommSemiring F] [Fintype τ]
    (φ : τ → MvPolynomial σ F) (k : σ) (P : MvPolynomial τ F) :
    MvPolynomial.pderiv k (MvPolynomial.aeval φ P) =
      ∑ u : τ, MvPolynomial.aeval φ (MvPolynomial.pderiv u P) * MvPolynomial.pderiv k (φ u) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p w hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, hp,
      MvPolynomial.pderiv_X, Pi.single_apply]
    simp_rw [map_add, add_mul, Finset.sum_add_distrib]
    have h1 :
        (∑ x : τ,
          MvPolynomial.aeval φ (p * if w = x then (1 : MvPolynomial τ F) else 0) *
            MvPolynomial.pderiv k (φ x)) =
        MvPolynomial.aeval φ p * MvPolynomial.pderiv k (φ w) := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro x _ hxw; simp [Ne.symm hxw]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    rw [h1]
    congr 1
    simp_rw [map_mul, MvPolynomial.aeval_X, mul_assoc, ← Finset.mul_sum]

private theorem pderiv_rename_inl_inr {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (j : Fin n) :
    MvPolynomial.pderiv (Sum.inr j)
      (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin n) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr => simp [map_add, hq, hr]
  | mul_X q i hq =>
    simp [map_mul, Derivation.leibniz, hq, MvPolynomial.pderiv_X]

private theorem pderiv_rename_inr_inl {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (i : Fin n) :
    MvPolynomial.pderiv (Sum.inl i)
      (MvPolynomial.rename (Sum.inr : Fin n → Fin n ⊕ Fin n) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr => simp [map_add, hq, hr]
  | mul_X q j hq =>
    simp [map_mul, Derivation.leibniz, hq, MvPolynomial.pderiv_X]

private theorem pderiv_rename_inl_inl {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (i : Fin n) :
    MvPolynomial.pderiv (Sum.inl i)
      (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin n) p) =
      MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr => simp [map_add, hq, hr]
  | mul_X q i' hq =>
    simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, smul_eq_mul, hq,
      MvPolynomial.pderiv_X, Pi.single_apply, Sum.inl.injEq]
    split_ifs <;> simp

private theorem pderiv_rename_inr_inr {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (j : Fin n) :
    MvPolynomial.pderiv (Sum.inr j)
      (MvPolynomial.rename (Sum.inr : Fin n → Fin n ⊕ Fin n) p) =
      MvPolynomial.rename Sum.inr (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr => simp [map_add, hq, hr]
  | mul_X q j' hq =>
    simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, smul_eq_mul, hq,
      MvPolynomial.pderiv_X, Pi.single_apply, Sum.inr.injEq]
    split_ifs <;> simp

/-- **Lemma 4.2 (`lem:comm-matrix`, first part; Appendix A)**: for any polynomial-evaluation
representation $g(X, Y) = P(a_1(X), \dots, a_{r_1}(X), b_1(Y), \dots, b_{r_2}(Y))$ over a field
$F$, $\mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g) \le \min(r_1, r_2)$ (`main.tex:1131, 2605`). -/
theorem rank_mixedHessianPoly_le_min_of_repr {F : Type*} [Field F] {n r₁ r₂ : ℕ}
    {g : MvPolynomial (Fin n ⊕ Fin n) F} (rep : PolyEvalRepr g r₁ r₂) :
    (mixedHessianPolyOverRat g).rank ≤ min r₁ r₂ := by
  let R := MvPolynomial (Fin n ⊕ Fin n) F
  let K := FractionRing R
  let φ : Fin r₁ ⊕ Fin r₂ → R :=
    Sum.elim (fun p ↦ MvPolynomial.rename Sum.inl (rep.a p))
      (fun q ↦ MvPolynomial.rename Sum.inr (rep.b q))
  let JX : Matrix (Fin n) (Fin r₁) R :=
    Matrix.of fun i p ↦ MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i (rep.a p))
  let JY : Matrix (Fin n) (Fin r₂) R :=
    Matrix.of fun j q ↦ MvPolynomial.rename Sum.inr (MvPolynomial.pderiv j (rep.b q))
  let HQ : Matrix (Fin r₁) (Fin r₂) R :=
    Matrix.of fun p q ↦
      MvPolynomial.aeval φ (MvPolynomial.pderiv (Sum.inl p) (MvPolynomial.pderiv (Sum.inr q) rep.P))
  have hfact : mixedHessianPoly g = JX * HQ * JYᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [mixedHessianPoly_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      JX, JY, HQ]
    have hY : MvPolynomial.pderiv (Sum.inr j) g =
        ∑ q : Fin r₂, MvPolynomial.aeval φ (MvPolynomial.pderiv (Sum.inr q) rep.P) *
          MvPolynomial.rename Sum.inr (MvPolynomial.pderiv j (rep.b q)) := by
      conv_lhs => rw [rep.eq_comp]
      rw [pderiv_aeval_sum, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, pderiv_rename_inl_inr, mul_zero,
        Finset.sum_const_zero, zero_add, pderiv_rename_inr_inr]
      rfl
    rw [hY, map_sum]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Derivation.leibniz, pderiv_rename_inr_inl, smul_zero, zero_add, smul_eq_mul,
      pderiv_aeval_sum, Fintype.sum_sum_type]
    simp only [φ, Sum.elim_inl, Sum.elim_inr, pderiv_rename_inl_inl, pderiv_rename_inr_inl,
      mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  let JXK : Matrix (Fin n) (Fin r₁) K := JX.map (algebraMap R K)
  let JYK : Matrix (Fin n) (Fin r₂) K := JY.map (algebraMap R K)
  let HQK : Matrix (Fin r₁) (Fin r₂) K := HQ.map (algebraMap R K)
  have hfactK : mixedHessianPolyOverRat g = JXK * HQK * JYKᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [mixedHessianPolyOverRat_apply, hfact]
    simp [Matrix.mul_apply, JXK, JYK, HQK, R, K]
  rw [hfactK, le_min_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left JXK (HQK * JYKᵀ)).trans (Matrix.rank_le_width JXK)
  · exact (Matrix.rank_mul_le_right (JXK * HQK) JYKᵀ).trans (Matrix.rank_le_height JYKᵀ)

/-- **Lemma 4.2 (`lem:comm-matrix`, second part)**: for every $g \in F[X, Y]$ over a field $F$,
$c(g) \ge 2 \cdot \mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g)$ (`main.tex:1133`). -/
theorem two_mul_rank_mixedHessianPoly_le_polyCommComplexity {F : Type*} [Field F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) :
    2 * (mixedHessianPolyOverRat g).rank ≤ polyCommComplexity g := by
  rw [le_polyCommComplexity_iff]
  intro r₁ r₂ ⟨rep⟩
  have hmin := rank_mixedHessianPoly_le_min_of_repr rep
  omega

/-! ### Example 2.7 and Example 4.3: Inner product polynomial (`main.tex:449, 1141`) -/

/-- **Example 2.7 (`ex:inner-product`)**: explicit $(n, n)$ polynomial-evaluation representation of
$\mathsf{IP}_n$, yielding $c(\mathsf{IP}_n) \le 2n$ (`main.tex:449-459`). -/
theorem polyCommComplexity_ipPoly_le {F : Type*} [CommSemiring F] (n : ℕ) :
    polyCommComplexity (ipPoly F n) ≤ 2 * n :=
  polyCommComplexity_le_two_mul_n (ipPoly F n)

/-- **Example 4.3 (`ex:tight-innter-product`, matrix formula)**: the mixed Hessian of
$\mathsf{IP}_n(X, Y) = \sum_{i=1}^n X_i Y_i$ is the $n \times n$ identity matrix
(`main.tex:1147`). -/
theorem mixedHessianPoly_ipPoly (F : Type*) [CommSemiring F] (n : ℕ) :
    mixedHessianPoly (ipPoly F n) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [mixedHessianPoly_apply, pderiv_inr_ipPoly]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := fun h ↦ hij (Sum.inl.inj h).symm
    simp [MvPolynomial.pderiv_X, hij, hne]

/-- **Example 4.3 (`ex:tight-innter-product`, rank)**:
$\mathrm{rank}\,\mathsf{H}_{X|Y}(\mathsf{IP}_n) = n$ (`main.tex:1147`). -/
theorem rank_mixedHessianPoly_ipPoly (F : Type*) [Field F] (n : ℕ) :
    (mixedHessianPolyOverRat (ipPoly F n)).rank = n := by
  have h1 : mixedHessianPolyOverRat (ipPoly F n) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [mixedHessianPolyOverRat_apply, mixedHessianPoly_ipPoly]
    simp [Matrix.one_apply, apply_ite]
  rw [h1]
  simp

/-- **Example 4.3 (`ex:tight-innter-product`, tight complexity)**: $c(\mathsf{IP}_n) = 2n$
(`main.tex:1148`). -/
theorem polyCommComplexity_ipPoly (F : Type*) [Field F] (n : ℕ) :
    polyCommComplexity (ipPoly F n) = 2 * n := by
  refine le_antisymm (polyCommComplexity_ipPoly_le n) ?_
  simpa [rank_mixedHessianPoly_ipPoly] using
    two_mul_rank_mixedHessianPoly_le_polyCommComplexity (ipPoly F n)

/-! ### Lemma 4.4: Rank of multiples `g = p^m h` (`main.tex:1153-1216`) -/

private theorem pderiv_pow_poly {R σ : Type*} [CommRing R]
    (k : σ) (p : MvPolynomial σ R) :
    ∀ d : ℕ, MvPolynomial.pderiv k (p ^ (d + 1)) =
      ((d + 1 : ℕ) : MvPolynomial σ R) * p ^ d * MvPolynomial.pderiv k p
  | 0 => by simp
  | d + 1 => by
    rw [pow_succ p (d + 1), Derivation.leibniz, pderiv_pow_poly k p d]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem rank_vecMulVec_le_one {K : Type*} [Field K] {n : ℕ} (u v : Fin n → K) :
    (Matrix.vecMulVec u v).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le u v

private theorem matrix_rank_add_le {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have h1 := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

/-- **Lemma 4.4 (`lem:general-rank`)**: over a field $F$ of characteristic zero, if
$p \in F[X, Y]$ is irreducible, some $r \times r$ minor of $\mathsf{H}_{X|Y}(p)$ is not divisible by
$p$, and $g = p^m h$ with $m \ge 1$ and $p \nmid h$, then
$\mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g) \ge r - 2$ (`main.tex:1153-1168`). -/
theorem rank_mixedHessianPoly_mul_pow_ge {F : Type*} [Field F] [CharZero F] {n r m : ℕ}
    {p h : MvPolynomial (Fin n ⊕ Fin n) F} (hp : Irreducible p)
    (rowIdx colIdx : Fin r → Fin n)
    (hminor : ¬ (p ∣ ((mixedHessianPoly p).submatrix rowIdx colIdx).det))
    (hm : 1 ≤ m) (hh : ¬ (p ∣ h)) :
    (r : ℤ) - 2 ≤ ((mixedHessianPolyOverRat (p ^ m * h)).rank : ℤ) := by
  let R := MvPolynomial (Fin n ⊕ Fin n) F
  let K := FractionRing R
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 1 := Nat.exists_eq_add_of_le' hm
  -- Product rule decomposition: `H(p^(d+1) * h) = p^d • M + R₁ + R₂`.
  let mR : R := ((d + 1 : ℕ) : R)
  let M : Matrix (Fin n) (Fin n) R :=
    (mR * h) • mixedHessianPoly p + p • mixedHessianPoly h
  let R₁ : Matrix (Fin n) (Fin n) R :=
    Matrix.vecMulVec (fun i ↦ mR * p ^ d * gradX p i) (gradY h)
  let R₂ : Matrix (Fin n) (Fin n) R :=
    Matrix.vecMulVec (fun i ↦ mR * gradX (p ^ d * h) i) (gradY p)
  have hdecomp : mixedHessianPoly (p ^ (d + 1) * h) = (p ^ d) • M + R₁ + R₂ := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [M, R₁, R₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    rw [mixedHessianPoly_apply_eq_gradX_gradY]
    have hYj : gradY (p ^ (d + 1) * h) j =
        p ^ (d + 1) * gradY h j + mR * (p ^ d * h) * gradY p j := by
      rw [gradY_mul, gradY_pow]
      simp only [Nat.add_sub_cancel, mR]
      ring
    have hmR0 : gradX mR i = 0 := by
      have hmR_eq : mR = MvPolynomial.C ((d + 1 : ℕ) : F) := by simp [mR]
      rw [hmR_eq, gradX_C]
    rw [hYj, gradX_add, gradX_mul, gradX_pow, gradX_mul, gradX_mul, hmR0,
      ← mixedHessianPoly_apply_eq_gradX_gradY, ← mixedHessianPoly_apply_eq_gradX_gradY]
    simp only [Nat.add_sub_cancel, mR]
    ring
  -- Check that the `r × r` minor of `M` is nonzero modulo `Ideal.span {p}`.
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have : (Ideal.span ({p} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  let π := Ideal.Quotient.mk (Ideal.span ({p} : Set R))
  have hπ_p : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p)
  have hminor_M_ne : ((M.submatrix rowIdx colIdx).det : R) ≠ 0 := by
    intro hdet0
    have hq0 : π (M.submatrix rowIdx colIdx).det = 0 := by rw [hdet0, map_zero]
    rw [RingHom.map_det] at hq0
    have hmat_eq : π.mapMatrix (M.submatrix rowIdx colIdx) =
        π (mR * h) • π.mapMatrix ((mixedHessianPoly p).submatrix rowIdx colIdx) := by
      ext a b
      simp [M, hπ_p]
    rw [hmat_eq, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det] at hq0
    rcases mul_eq_zero.mp hq0 with hpow0 | hdet_p0
    · have hmh0 : π (mR * h) = 0 := eq_zero_of_pow_eq_zero hpow0
      rw [map_mul] at hmh0
      rcases mul_eq_zero.mp hmh0 with hm0 | hh0
      · have hm_dvd : p ∣ mR := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm0)
        have hm_unit : IsUnit mR := by
          have hmF_ne : ((d + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
          have hC : mR = MvPolynomial.C ((d + 1 : ℕ) : F) := by simp [mR]
          rw [hC]
          exact (IsUnit.mk0 _ hmF_ne).map MvPolynomial.C
        exact hp.not_isUnit (isUnit_of_dvd_unit hm_dvd hm_unit)
      · exact hh (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh0))
    · exact hminor (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hdet_p0))
  -- Deduce `rowIdx` and `colIdx` are injective, and `rank (p^d • M)_K ≥ r`.
  have hrow_inj : Function.Injective rowIdx := by
    by_contra hni
    rw [Function.not_injective_iff] at hni
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hni
    exact hminor_M_ne (Matrix.det_zero_of_row_eq hab_ne (by ext j; simp [hab_eq]))
  have hcol_inj : Function.Injective colIdx := by
    by_contra hni
    rw [Function.not_injective_iff] at hni
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hni
    exact hminor_M_ne (Matrix.det_zero_of_column_eq hab_ne (fun i ↦ by simp [hab_eq]))
  let MK : Matrix (Fin n) (Fin n) K := (algebraMap R K).mapMatrix M
  have hMK_sub_det : (MK.submatrix rowIdx colIdx).det ≠ 0 := by
    have hmap : MK.submatrix rowIdx colIdx =
        (algebraMap R K).mapMatrix (M.submatrix rowIdx colIdx) := by
      ext a b; simp [MK]
    rw [hmap, ← RingHom.map_det]
    exact fun h0 ↦ hminor_M_ne (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hMK_sub_rank : (MK.submatrix rowIdx colIdx).rank = r := by
    have hunit : IsUnit (MK.submatrix rowIdx colIdx).det := hMK_sub_det.isUnit
    have hmul := Matrix.mul_nonsing_inv (MK.submatrix rowIdx colIdx) hunit
    refine le_antisymm ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin r)) ?_
    calc r = (1 : Matrix (Fin r) (Fin r) K).rank := by simp
      _ = ((MK.submatrix rowIdx colIdx) * (MK.submatrix rowIdx colIdx)⁻¹).rank := by rw [hmul]
      _ ≤ (MK.submatrix rowIdx colIdx).rank := Matrix.rank_mul_le_left _ _
  -- `MK.submatrix rowIdx colIdx = P_row * MK * P_col`, so `r ≤ MK.rank`.
  have hr_le_MK : r ≤ MK.rank := by
    let P_row : Matrix (Fin r) (Fin n) K :=
      Matrix.of fun a i ↦ if rowIdx a = i then 1 else 0
    let P_col : Matrix (Fin n) (Fin r) K :=
      Matrix.of fun j b ↦ if j = colIdx b then 1 else 0
    have hsub_prod : MK.submatrix rowIdx colIdx = P_row * MK * P_col := by
      ext a b
      simp [P_row, P_col, Matrix.mul_apply]
    rw [← hMK_sub_rank, hsub_prod]
    exact (Matrix.rank_mul_le_left _ P_col).trans (Matrix.rank_mul_le_right P_row MK)
  -- Scale by `(algebraMap R K p) ^ d ≠ 0`.
  let cK : K := algebraMap R K (p ^ d)
  have hcK_ne : cK ≠ 0 := by
    intro hc0
    exact pow_ne_zero d hp.ne_zero (IsFractionRing.injective R K (hc0.trans (map_zero _).symm))
  have hr_le_cMK : r ≤ (cK • MK).rank := by
    have hback : MK = cK⁻¹ • (cK • MK) := by rw [inv_smul_smul₀ hcK_ne]
    have h1 : MK.rank ≤ (cK • MK).rank := by
      conv_lhs => rw [hback]
      have hdiag : cK⁻¹ • (cK • MK) =
          Matrix.diagonal (fun _ : Fin n ↦ cK⁻¹) * (cK • MK) := by
        ext i j; rw [Matrix.diagonal_mul]; simp
      rw [hdiag]
      exact Matrix.rank_mul_le_right _ _
    exact hr_le_MK.trans h1
  -- Apply `rank (A + B) ≤ rank A + rank B` to remove the two rank-`≤ 1` matrices.
  let R₁K : Matrix (Fin n) (Fin n) K := (algebraMap R K).mapMatrix R₁
  let R₂K : Matrix (Fin n) (Fin n) K := (algebraMap R K).mapMatrix R₂
  have hR₁_le : (-R₁K).rank ≤ 1 := by
    have heq : -R₁K = Matrix.vecMulVec
        (fun i ↦ -algebraMap R K (mR * p ^ d * gradX p i))
        (fun j ↦ algebraMap R K (gradY h j)) := by
      ext i j; simp [R₁K, R₁, Matrix.vecMulVec_apply]
    rw [heq]; exact rank_vecMulVec_le_one _ _
  have hR₂_le : (-R₂K).rank ≤ 1 := by
    have heq : -R₂K = Matrix.vecMulVec
        (fun i ↦ -algebraMap R K (mR * gradX (p ^ d * h) i))
        (fun j ↦ algebraMap R K (gradY p j)) := by
      ext i j; simp [R₂K, R₂, Matrix.vecMulVec_apply]
    rw [heq]; exact rank_vecMulVec_le_one _ _
  have hHK_eq : cK • MK = mixedHessianPolyOverRat (p ^ (d + 1) * h) + (-R₁K) + (-R₂K) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.add_apply, Matrix.add_apply, mixedHessianPolyOverRat_apply, hdecomp]
    simp [cK, MK, R₁K, R₂K]
    ring
  have htri : (cK • MK).rank ≤ (mixedHessianPolyOverRat (p ^ (d + 1) * h)).rank + 1 + 1 := by
    rw [hHK_eq]
    exact (matrix_rank_add_le _ (-R₂K)).trans
      (Nat.add_le_add (matrix_rank_add_le _ (-R₁K)) hR₂_le |>.trans
        (Nat.add_le_add_right (Nat.add_le_add_left hR₁_le _) 1))
  have hr_nat : r ≤ (mixedHessianPolyOverRat (p ^ (d + 1) * h)).rank + 2 := hr_le_cMK.trans htri
  omega

/-- Natural-number form of Lemma 4.4 (`lem:general-rank`). -/
theorem rank_mixedHessianPoly_mul_pow_ge_nat {F : Type*} [Field F] [CharZero F] {n r m : ℕ}
    {p h : MvPolynomial (Fin n ⊕ Fin n) F} (hp : Irreducible p)
    (rowIdx colIdx : Fin r → Fin n)
    (hminor : ¬ (p ∣ ((mixedHessianPoly p).submatrix rowIdx colIdx).det))
    (hm : 1 ≤ m) (hh : ¬ (p ∣ h)) :
    r - 2 ≤ (mixedHessianPolyOverRat (p ^ m * h)).rank := by
  have h := rank_mixedHessianPoly_mul_pow_ge hp rowIdx colIdx hminor hm hh
  omega

/-! ### Lemma 8.3 & Lemma 4.5: Fractional and polynomial full-rank criteria (`main.tex:1224,
  2274`) -/

/-- Quotient rule for `ratPderiv` on `FractionRing (MvPolynomial σ F)`. -/
private theorem ratPderiv_div {σ F : Type*} [Field F] (k : σ)
    (u v : FractionRing (MvPolynomial σ F)) (hv : v ≠ 0) :
    ratPderiv k (u / v) = (v * ratPderiv k u - u * ratPderiv k v) / v ^ 2 := by
  have hmul : v * (u / v) = u := mul_div_cancel₀ u hv
  have hder := congrArg (ratPderiv k) hmul
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hder
  rw [eq_div_iff (pow_ne_zero 2 hv)]
  calc ratPderiv k (u / v) * v ^ 2
      = (v * ratPderiv k (u / v) + (u / v) * ratPderiv k v) * v -
          (v * (u / v)) * ratPderiv k v := by ring
    _ = ratPderiv k u * v - u * ratPderiv k v := by rw [hder, hmul]
    _ = v * ratPderiv k u - u * ratPderiv k v := by ring

/-- Second mixed quotient identity clearing `b ^ 3` for `U / b` in `FractionRing`. -/
private theorem b_cube_mul_mixedHessianRat_div {F : Type*} [Field F] {n : ℕ}
    (U b : MvPolynomial (Fin n ⊕ Fin n) F) (hb : b ≠ 0) (i j : Fin n) :
    (algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
        (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) b) ^ 3 *
      mixedHessianRat (algebraMap _ _ U / algebraMap _ _ b) i j =
    algebraMap _ _
      (b ^ 2 * mixedHessianPoly U i j -
        b * gradX U i * gradY b j -
        b * gradX b i * gradY U j +
        (2 * gradX b i * gradY b j - b * mixedHessianPoly b i j) * U) := by
  have hbK : algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
      (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) b ≠ 0 :=
    fun h ↦ hb (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have hb2K : algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
      (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) (b ^ 2) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero 2 hbK
  have hpY (q : MvPolynomial (Fin n ⊕ Fin n) F) :
      MvPolynomial.pderiv (Sum.inr j) q = gradY q j := rfl
  have hpX (q : MvPolynomial (Fin n ⊕ Fin n) F) :
      MvPolynomial.pderiv (Sum.inl i) q = gradX q i := rfl
  have hdiv1 :
      ratPderiv (Sum.inr j) (algebraMap _ _ U / algebraMap _ _ b) =
        algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
          (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F))
            (b * gradY U j - U * gradY b j) /
          algebraMap _ _ (b ^ 2) := by
    rw [ratPderiv_div (Sum.inr j) _ _ hbK, ratPderiv_algebraMap, ratPderiv_algebraMap,
      hpY U, hpY b, ← map_mul, ← map_mul, ← map_sub, ← map_pow]
  rw [mixedHessianRat_apply, hdiv1,
    ratPderiv_div (Sum.inl i) _ _ hb2K, ratPderiv_algebraMap, ratPderiv_algebraMap, hpX, hpX]
  have hnum_der :
      gradX (b * gradY U j - U * gradY b j) i =
      b * mixedHessianPoly U i j + gradX b i * gradY U j -
        (U * mixedHessianPoly b i j + gradX U i * gradY b j) := by
    rw [gradX_sub, gradX_mul, gradX_mul,
      ← mixedHessianPoly_apply_eq_gradX_gradY, ← mixedHessianPoly_apply_eq_gradX_gradY]
    ring
  have hden_der : gradX (b ^ 2) i = 2 * b * gradX b i := by
    rw [gradX_pow]
    simp
  rw [hnum_der, hden_der, ← map_mul, ← map_mul, ← map_sub]
  have hpoly :
      b ^ 2 * (b * mixedHessianPoly U i j + gradX b i * gradY U j -
          (U * mixedHessianPoly b i j + gradX U i * gradY b j)) -
        (b * gradY U j - U * gradY b j) *
          (2 * b * gradX b i) =
      b * (b ^ 2 * mixedHessianPoly U i j -
        b * gradX U i * gradY b j -
        b * gradX b i * gradY U j +
        (2 * gradX b i * gradY b j - b * mixedHessianPoly b i j) * U) := by
    ring
  rw [hpoly, map_mul, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hb2K), map_pow]
  ring

/-- Block-matrix determinant identity over any commutative ring `R`:
`p ^ n * det [[M, λ x], [y^T, -p]] = -p * det (λ x y^T + p M)`. -/
private theorem pow_mul_det_bordered_eq_neg_mul_det {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (x y : Fin n → R) (lam p : R) :
    p ^ n * (Matrix.fromBlocks M (Matrix.of fun i (_ : Unit) ↦ lam * x i)
      (Matrix.of fun (_ : Unit) j ↦ y j) (Matrix.of fun _ _ ↦ -p)).det =
    (-p) * (lam • Matrix.vecMulVec x y + p • M).det := by
  let X₁ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    Matrix.fromBlocks M (Matrix.of fun i (_ : Unit) ↦ lam * x i)
      (Matrix.of fun (_ : Unit) j ↦ y j) (Matrix.of fun _ _ ↦ -p)
  let X₂ : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    Matrix.fromBlocks (p • (1 : Matrix (Fin n) (Fin n) R)) 0
      (Matrix.of fun (_ : Unit) j ↦ y j) (1 : Matrix Unit Unit R)
  have hprod : X₁ * X₂ =
      Matrix.fromBlocks (lam • Matrix.vecMulVec x y + p • M)
        (Matrix.of fun i (_ : Unit) ↦ lam * x i)
        0 (Matrix.of fun _ _ ↦ -p) := by
    simp only [X₁, X₂, Matrix.fromBlocks_multiply]
    congr 1
    · ext i j
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
      ring
    · ext i u; cases u; simp
    · ext u j; cases u
      simp [Matrix.mul_apply]
    · ext u v; cases u; cases v; simp
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁] at hdet
  simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
    Matrix.det_unique, Matrix.of_apply, Matrix.one_apply, ↓reduceIte] at hdet
  dsimp only [X₁] at hdet
  linear_combination hdet

/-- Scaling the `(1, 1)` block of a bordered `(n + 1) × (n + 1)` matrix with bottom-right `0`
scales the determinant by `c ^ (n - 1)` when `n ≥ 1`. -/
private theorem det_fromBlocks_smul_zero_corner {R : Type*} [CommRing R] {k : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (x y : Fin (k + 1) → R) (c : R) :
    (Matrix.fromBlocks (c • H) (Matrix.of fun i (_ : Unit) ↦ x i)
      (Matrix.of fun (_ : Unit) j ↦ y j) (0 : Matrix Unit Unit R)).det =
    c ^ k * (Matrix.fromBlocks H (Matrix.of fun i (_ : Unit) ↦ x i)
      (Matrix.of fun (_ : Unit) j ↦ y j) (0 : Matrix Unit Unit R)).det := by
  let Bc := Matrix.fromBlocks (c • H) (Matrix.of fun i (_ : Unit) ↦ x i)
    (Matrix.of fun (_ : Unit) j ↦ y j) (0 : Matrix Unit Unit R)
  let B1 := Matrix.fromBlocks H (Matrix.of fun i (_ : Unit) ↦ x i)
    (Matrix.of fun (_ : Unit) j ↦ y j) (0 : Matrix Unit Unit R)
  change Bc.det = c ^ k * B1.det
  rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hfix : σ (Sum.inr ()) = Sum.inr ()
  · have hBc0 : (∏ u : Fin (k + 1) ⊕ Unit, Bc (σ u) u) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Sum.inr ())) (by simp [Bc, hfix])
    have hB10 : (∏ u : Fin (k + 1) ⊕ Unit, B1 (σ u) u) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Sum.inr ())) (by simp [B1, hfix])
    rw [hBc0, hB10, mul_zero, mul_zero]
  · -- Exactly one `i₀ : Fin (k + 1)` satisfies `σ (Sum.inl i₀) = Sum.inr ()`.
    have hex : ∃ i₀ : Fin (k + 1), σ (Sum.inl i₀) = Sum.inr () := by
      rcases hpre : σ⁻¹ (Sum.inr ()) with i₀ | u
      · exact ⟨i₀, by simpa using (congrArg σ hpre).symm⟩
      · cases u
        exact absurd (by simpa using (congrArg σ hpre).symm) hfix
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Fintype.univ_punit, Finset.prod_singleton]
    rcases h_inr : σ (Sum.inr ()) with j₀ | u
    · have h_end : Bc (Sum.inl j₀) (Sum.inr ()) = x j₀ ∧
          B1 (Sum.inl j₀) (Sum.inr ()) = x j₀ := by simp [Bc, B1]
      rw [h_end.1, h_end.2]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₀_val : Bc (σ (Sum.inl i₀)) (Sum.inl i₀) = y i₀ ∧
          B1 (σ (Sum.inl i₀)) (Sum.inl i₀) = y i₀ := by simp [Bc, B1, hi₀]
      rw [hi₀_val.1, hi₀_val.2]
      have hrest :
          (∏ i ∈ Finset.univ.erase i₀, Bc (σ (Sum.inl i)) (Sum.inl i)) =
            c ^ k * ∏ i ∈ Finset.univ.erase i₀, B1 (σ (Sum.inl i)) (Sum.inl i) := by
        have hterm (i : Fin (k + 1)) (hi : i ∈ Finset.univ.erase i₀) :
            Bc (σ (Sum.inl i)) (Sum.inl i) = c * B1 (σ (Sum.inl i)) (Sum.inl i) := by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          rcases hσi : σ (Sum.inl i) with r | u'
          · simp [Bc, B1]
          · cases u'
            exact absurd (Sum.inl_injective (σ.injective (hσi.trans hi₀.symm))) hne
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        simp
      rw [hrest]
      ring
    · cases u; exact absurd h_inr hfix

/-- Eliminating rank-one perturbations `vecMulVec x u + vecMulVec v y` from the `(1, 1)` block of a
bordered matrix whose bottom-right corner is `0`. -/
private theorem det_fromBlocks_add_vecMulVec_zero_corner {R : Type*} [CommRing R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) (x y u v : Fin n → R) :
    (Matrix.fromBlocks (H + Matrix.vecMulVec x u + Matrix.vecMulVec v y)
      (Matrix.of fun i (_ : Unit) ↦ x i)
      (Matrix.of fun (_ : Unit) j ↦ y j) (0 : Matrix Unit Unit R)).det =
    (Matrix.fromBlocks H (Matrix.of fun i (_ : Unit) ↦ x i)
      (Matrix.of fun (_ : Unit) j ↦ y j) (0 : Matrix Unit Unit R)).det := by
  -- Multiply on the left by `fromBlocks 1 (-col v) 0 1` (det 1) and on the right by
  -- `fromBlocks 1 0 (-row u) 1` (det 1)!
  let L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    Matrix.fromBlocks 1 (Matrix.of fun i (_ : Unit) ↦ -v i) 0 1
  let U_mat : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    Matrix.fromBlocks 1 0 (Matrix.of fun (_ : Unit) j ↦ -u j) 1
  let B_pert := Matrix.fromBlocks (H + Matrix.vecMulVec x u + Matrix.vecMulVec v y)
    (Matrix.of fun i (_ : Unit) ↦ x i)
    (Matrix.of fun (_ : Unit) j ↦ y j) (0 : Matrix Unit Unit R)
  let B_clean := Matrix.fromBlocks H (Matrix.of fun i (_ : Unit) ↦ x i)
    (Matrix.of fun (_ : Unit) j ↦ y j) (0 : Matrix Unit Unit R)
  have hprod : L * B_pert * U_mat = B_clean := by
    simp only [L, U_mat, B_pert, B_clean, Matrix.fromBlocks_multiply]
    congr 1
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.zero_apply,
        ite_mul, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Fintype.univ_punit,
        Finset.sum_singleton, Matrix.of_apply, Matrix.vecMulVec_apply, Finset.sum_const_zero]
      ring
    · ext i w; cases w; simp
    · ext w j; cases w; simp
    · ext w₁ w₂; cases w₁; cases w₂; simp
  have hL_det : L.det = 1 := by simp [L]
  have hU_det : U_mat.det = 1 := by simp [U_mat]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one] at hdet
  exact hdet

/-- **Lemma 8.3 (`lem:full-rank-criteria-fractional`, determinant nonvanishing)**: over a field $F$
of characteristic zero, if $p \in F[X, Y]$ is irreducible with $p \nmid R_p$, then for every
$g = p^m \frac{a}{b}$ with $m \ge 2$, $a \neq 0$, $b \neq 0$, $p \nmid a$, and $p \nmid b$,
$\det \mathsf{H}_{X|Y}(g) \neq 0$ (`main.tex:2274-2407`). -/
theorem det_mixedHessianRat_pow_mul_div_ne_zero {F : Type*} [Field F] [CharZero F] {n m : ℕ}
    {p a b : MvPolynomial (Fin n ⊕ Fin n) F} (hp : Irreducible p)
    (hRp : ¬ (p ∣ borderedHessianDet p)) (hm : 2 ≤ m)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ¬ (p ∣ a)) (hb : ¬ (p ∣ b)) :
    (mixedHessianRat
      ((algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
          (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) p) ^ m *
        (algebraMap _ _ a / algebraMap _ _ b))).det ≠ 0 := by
  let R := MvPolynomial (Fin n ⊕ Fin n) F
  let K := FractionRing R
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := Nat.exists_eq_add_of_le' hn_pos
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 2 := Nat.exists_eq_add_of_le' hm
  have hg_eq :
      (algebraMap R K p) ^ (d + 2) * (algebraMap R K a / algebraMap R K b) =
        algebraMap R K (p ^ (d + 2) * a) / algebraMap R K b := by
    rw [map_mul, map_pow, mul_div_assoc]
  rw [hg_eq]
  -- Multiply the matrix by `b ^ 3 ≠ 0` in `K` and factor out `p ^ d`.
  let U : R := p ^ (d + 2) * a
  let mR : R := ((d + 2 : ℕ) : R)
  let m1R : R := ((d + 1 : ℕ) : R)
  let lam : R := mR * m1R * a * b ^ 2
  let M_rem : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i j ↦
      mR * a * b ^ 2 * mixedHessianPoly p i j +
      mR * b * gradX p i * (b * gradY a j - a * gradY b j) +
      mR * b * (b * gradX a i - a * gradX b i) * gradY p j +
      p * (b ^ 2 * mixedHessianPoly a i j -
        b * gradX a i * gradY b j -
        b * gradX b i * gradY a j +
        (2 * gradX b i * gradY b j - b * mixedHessianPoly b i j) * a)
  have hclear (i j : Fin (k + 1)) :
      (algebraMap R K b) ^ 3 * mixedHessianRat (algebraMap R K U / algebraMap R K b) i j =
        algebraMap R K (p ^ d * (lam * gradX p i * gradY p j + p * M_rem i j)) := by
    rw [b_cube_mul_mixedHessianRat_div U b hb0 i j]
    congr 1
    have hsub : d + 2 - 1 = d + 1 := rfl
    have hUX : gradX U i = p ^ d * (mR * p * a * gradX p i + p ^ 2 * gradX a i) := by
      dsimp only [U]
      rw [gradX_mul, gradX_pow, hsub]
      simp only [mR]
      ring
    have hUY : gradY U j = p ^ d * (mR * p * a * gradY p j + p ^ 2 * gradY a j) := by
      dsimp only [U]
      rw [gradY_mul, gradY_pow, hsub]
      simp only [mR]
      ring
    have hUXY : mixedHessianPoly U i j =
        p ^ d * (mR * m1R * a * gradX p i * gradY p j +
          p * (mR * a * mixedHessianPoly p i j +
            mR * gradX p i * gradY a j +
            mR * gradX a i * gradY p j +
            p * mixedHessianPoly a i j)) := by
      rw [mixedHessianPoly_apply_eq_gradX_gradY, hUY]
      have hmR0 : gradX mR i = 0 := by
        have hmR_eq : mR = MvPolynomial.C ((d + 2 : ℕ) : F) :=
          (map_natCast (MvPolynomial.C : F →+* R) (d + 2)).symm
        rw [hmR_eq, gradX_C]
      have hp_mul : p ^ d * (mR * p * a * gradY p j + p ^ 2 * gradY a j) =
          mR * (p ^ (d + 1) * a) * gradY p j + p ^ (d + 2) * gradY a j := by ring
      rw [hp_mul, gradX_add, gradX_mul, gradX_mul, gradX_mul, gradX_pow,
        gradX_mul, gradX_pow, hsub, hmR0,
        ← mixedHessianPoly_apply_eq_gradX_gradY, ← mixedHessianPoly_apply_eq_gradX_gradY]
      simp only [Nat.add_sub_cancel, mR, m1R]
      ring
    rw [hUX, hUY, hUXY]
    simp only [U, lam, M_rem, Matrix.of_apply]
    ring
  -- Show `(lam • vecMulVec (gradX p) (gradY p) + p • M_rem).det ≠ 0` in `R`.
  let N_mat : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    lam • Matrix.vecMulVec (gradX p) (gradY p) + p • M_rem
  let B_mat : Matrix (Fin (k + 1) ⊕ Unit) (Fin (k + 1) ⊕ Unit) R :=
    Matrix.fromBlocks M_rem (Matrix.of fun i (_ : Unit) ↦ lam * gradX p i)
      (Matrix.of fun (_ : Unit) j ↦ gradY p j) (Matrix.of fun _ _ ↦ -p)
  have hB_det_ne : B_mat.det ≠ 0 := by
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    have : (Ideal.span ({p} : Set R)).IsPrime :=
      (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
    let π := Ideal.Quotient.mk (Ideal.span ({p} : Set R))
    have hπ_p : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p)
    intro hB0
    have hq0 : π B_mat.det = 0 := by rw [hB0, map_zero]
    rw [RingHom.map_det] at hq0
    -- Pull `π lam` out of the last column `Sum.inr ()`.
    let xQ : Fin (k + 1) → R ⧸ Ideal.span ({p} : Set R) := fun i ↦ π (gradX p i)
    let yQ : Fin (k + 1) → R ⧸ Ideal.span ({p} : Set R) := fun j ↦ π (gradY p j)
    let uQ : Fin (k + 1) → R ⧸ Ideal.span ({p} : Set R) :=
      fun j ↦ π (mR * b * (b * gradY a j - a * gradY b j))
    let vQ : Fin (k + 1) → R ⧸ Ideal.span ({p} : Set R) :=
      fun i ↦ π (mR * b * (b * gradX a i - a * gradX b i))
    let cQ : R ⧸ Ideal.span ({p} : Set R) := π (mR * a * b ^ 2)
    let B_unscaled := Matrix.fromBlocks
      (cQ • π.mapMatrix (mixedHessianPoly p) + Matrix.vecMulVec xQ uQ + Matrix.vecMulVec vQ yQ)
      (Matrix.of fun i (_ : Unit) ↦ xQ i)
      (Matrix.of fun (_ : Unit) j ↦ yQ j)
      (0 : Matrix Unit Unit (R ⧸ Ideal.span ({p} : Set R)))
    have hB_col : π.mapMatrix B_mat =
        B_unscaled.updateCol (Sum.inr ())
          (π lam • fun r ↦ B_unscaled r (Sum.inr ())) := by
      ext r s
      rcases r with i | u <;> rcases s with j | w
      · simp [B_mat, B_unscaled, M_rem, hπ_p, xQ, yQ, uQ, vQ, cQ, Matrix.vecMulVec_apply]
        ring
      · cases w; simp [B_mat, B_unscaled, xQ]
      · cases u; simp [B_mat, B_unscaled, yQ]
      · cases u; cases w; simp [B_mat, B_unscaled, hπ_p]
    rw [hB_col, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self] at hq0
    have hclean := det_fromBlocks_add_vecMulVec_zero_corner
      (cQ • π.mapMatrix (mixedHessianPoly p)) xQ yQ uQ vQ
    have hscale := det_fromBlocks_smul_zero_corner
      (π.mapMatrix (mixedHessianPoly p)) xQ yQ cQ
    have hRp_map :
        (Matrix.fromBlocks (π.mapMatrix (mixedHessianPoly p))
          (Matrix.of fun i (_ : Unit) ↦ xQ i)
          (Matrix.of fun (_ : Unit) j ↦ yQ j)
          (0 : Matrix Unit Unit (R ⧸ Ideal.span ({p} : Set R)))).det =
        π (borderedHessianDet p) := by
      rw [map_borderedHessianDet]
      congr 1
      ext r s
      rcases r with i | u <;> rcases s with j | w <;> simp [xQ, yQ]
    dsimp only [B_unscaled] at hq0
    rw [hclean, hscale, hRp_map] at hq0
    -- In the integral domain `R ⧸ ⟨p⟩`, none of `π lam`, `cQ ^ k`, `π R_p` can vanish.
    have hnot_dvd_nat (t : ℕ) (ht : t ≠ 0) : π ((t : R)) ≠ 0 := by
      intro ht0
      have hdvd : p ∣ (t : R) := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht0)
      have hunit : IsUnit ((t : R)) := by
        have hC : ((t : R)) = MvPolynomial.C (t : F) := by simp
        rw [hC]
        exact (IsUnit.mk0 (t : F) (Nat.cast_ne_zero.mpr ht)).map MvPolynomial.C
      exact hp.not_isUnit (isUnit_of_dvd_unit hdvd hunit)
    have hπa : π a ≠ 0 :=
      fun h0 ↦ ha (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    have hπb : π b ≠ 0 :=
      fun h0 ↦ hb (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    have hπlam : π lam ≠ 0 := by
      simp only [lam, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hnot_dvd_nat (d + 2) (by omega))
        (hnot_dvd_nat (d + 1) (by omega))) hπa) (pow_ne_zero 2 hπb)
    have hcQ_ne : cQ ≠ 0 := by
      simp only [cQ, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero (hnot_dvd_nat (d + 2) (by omega)) hπa) (pow_ne_zero 2 hπb)
    have hπRp : π (borderedHessianDet p) ≠ 0 :=
      fun h0 ↦ hRp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    exact mul_ne_zero hπlam (mul_ne_zero (pow_ne_zero k hcQ_ne) hπRp) hq0
  have hN_det_ne : N_mat.det ≠ 0 := by
    have hid := pow_mul_det_bordered_eq_neg_mul_det M_rem (gradX p) (gradY p) lam p
    change p ^ (k + 1) * B_mat.det = (-p) * N_mat.det at hid
    intro hN0
    rw [hN0, mul_zero] at hid
    exact mul_ne_zero (pow_ne_zero (k + 1) hp.ne_zero) hB_det_ne hid
  -- Conclude `det (mixedHessianRat (U / b)) ≠ 0` by scaling with `(b ^ 3) ^ (k + 1) ≠ 0`.
  have hmatK :
      ((algebraMap R K b) ^ 3) • mixedHessianRat (algebraMap R K U / algebraMap R K b) =
        (algebraMap R K (p ^ d)) • (algebraMap R K).mapMatrix N_mat := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, N_mat,
      Matrix.add_apply, Matrix.vecMulVec_apply]
    rw [hclear i j, map_mul, mul_assoc]
  have hdetK := congrArg Matrix.det hmatK
  rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det] at hdetK
  intro hdet_rat0
  rw [hdet_rat0, mul_zero] at hdetK
  have hpd_ne : (algebraMap R K (p ^ d)) ^ (k + 1) ≠ 0 := by
    refine pow_ne_zero (k + 1) fun h0 ↦ ?_
    exact pow_ne_zero d hp.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hNK_ne : algebraMap R K N_mat.det ≠ 0 :=
    fun h0 ↦ hN_det_ne (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  exact mul_ne_zero hpd_ne hNK_ne hdetK.symm

/-- **Lemma 8.3 (`lem:full-rank-criteria-fractional`)**: over a field $F$ of characteristic zero, if
$p \in F[X, Y]$ is irreducible with $p \nmid R_p$, then for every $g = p^m \frac{a}{b}$ with
$m \ge 2$, $a, b \in F[X, Y] \setminus \{0\}$, $p \nmid a$, and $p \nmid b$,
$\mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g) = n$ (`main.tex:2274-2289`). -/
theorem rank_mixedHessianRat_pow_mul_div {F : Type*} [Field F] [CharZero F] {n m : ℕ}
    {p a b : MvPolynomial (Fin n ⊕ Fin n) F} (hp : Irreducible p)
    (hRp : ¬ (p ∣ borderedHessianDet p)) (hm : 2 ≤ m)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ¬ (p ∣ a)) (hb : ¬ (p ∣ b)) :
    (mixedHessianRat
      ((algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
          (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) p) ^ m *
        (algebraMap _ _ a / algebraMap _ _ b))).rank = n := by
  set M := mixedHessianRat
    ((algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
        (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) p) ^ m *
      (algebraMap _ _ a / algebraMap _ _ b))
  have hunit : IsUnit M.det :=
    (det_mixedHessianRat_pow_mul_div_ne_zero hp hRp hm ha0 hb0 ha hb).isUnit
  have hmul := Matrix.mul_nonsing_inv M hunit
  refine le_antisymm ((Matrix.rank_le_card_height M).trans_eq (Fintype.card_fin n)) ?_
  calc n = (1 : Matrix (Fin n) (Fin n)
            (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F))).rank := by simp
    _ = (M * M⁻¹).rank := by rw [hmul]
    _ ≤ M.rank := Matrix.rank_mul_le_left _ _

/-- Compatibility between `mixedHessianPolyOverRat` and `mixedHessianRat` on polynomials. -/
theorem mixedHessianPolyOverRat_eq_mixedHessianRat {F : Type*} [Field F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) :
    mixedHessianPolyOverRat g = mixedHessianRat (algebraMap _ _ g) :=
  (mixedHessianRat_algebraMap g).symm

/-- **Lemma 4.5 (`lem:full-rank-criterion`) & Remark 8.4**: over a field $F$ of characteristic zero,
if $p \in F[X, Y]$ is irreducible with $p \nmid R_p$, then for every $g = p^m h$ with $m \ge 2$ and
$p \nmid h$, $\mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g) = n$ (`main.tex:1224-1245, 2409-2411`). -/
theorem rank_mixedHessianPoly_pow_mul {F : Type*} [Field F] [CharZero F] {n m : ℕ}
    {p h : MvPolynomial (Fin n ⊕ Fin n) F} (hp : Irreducible p)
    (hRp : ¬ (p ∣ borderedHessianDet p)) (hm : 2 ≤ m) (hh : ¬ (p ∣ h)) :
    (mixedHessianPolyOverRat (p ^ m * h)).rank = n := by
  have hh0 : h ≠ 0 := fun h0 ↦ hh (h0 ▸ dvd_zero p)
  have hnot1 : ¬ (p ∣ (1 : MvPolynomial (Fin n ⊕ Fin n) F)) :=
    fun hd ↦ hp.not_isUnit (isUnit_of_dvd_one hd)
  rw [mixedHessianPolyOverRat_eq_mixedHessianRat, map_mul, map_pow, ← div_one (algebraMap _ _ h),
    ← map_one (algebraMap (MvPolynomial (Fin n ⊕ Fin n) F) _)]
  exact rank_mixedHessianRat_pow_mul_div hp hRp hm hh0 one_ne_zero hh hnot1

/-- Determinant nonvanishing form of Lemma 4.5 (`main.tex:1310`). -/
theorem det_mixedHessianPoly_pow_mul_ne_zero {F : Type*} [Field F] [CharZero F] {n m : ℕ}
    {p h : MvPolynomial (Fin n ⊕ Fin n) F} (hp : Irreducible p)
    (hRp : ¬ (p ∣ borderedHessianDet p)) (hm : 2 ≤ m) (hh : ¬ (p ∣ h)) :
    (mixedHessianPoly (p ^ m * h)).det ≠ 0 := by
  have hh0 : h ≠ 0 := fun h0 ↦ hh (h0 ▸ dvd_zero p)
  have hnot1 : ¬ (p ∣ (1 : MvPolynomial (Fin n ⊕ Fin n) F)) :=
    fun hd ↦ hp.not_isUnit (isUnit_of_dvd_one hd)
  have hdetK := det_mixedHessianRat_pow_mul_div_ne_zero hp hRp hm hh0 one_ne_zero hh hnot1
  rw [map_one, div_one, ← map_pow, ← map_mul, ← mixedHessianPolyOverRat_eq_mixedHessianRat,
    det_mixedHessianPolyOverRat] at hdetK
  exact fun h0 ↦ hdetK (by rw [h0, map_zero])

/-- **Remark 4.6 (`rmk:2n-lb-via-squaring`)**: if $p \in F[X, Y]$ is irreducible over a field $F$ of
characteristic zero with $p \nmid R_p$, and $g = p^m h$ with $m \ge 1$ and $p \nmid h$, then
$c(g) \ge c(g^2) \ge 2n$ (`main.tex:1319-1326`). -/
theorem polyCommComplexity_pow_mul_ge_two_mul_n {F : Type*} [Field F] [CharZero F] {n m : ℕ}
    {p h : MvPolynomial (Fin n ⊕ Fin n) F} (hp : Irreducible p)
    (hRp : ¬ (p ∣ borderedHessianDet p)) (hm : 1 ≤ m) (hh : ¬ (p ∣ h)) :
    2 * n ≤ polyCommComplexity (p ^ m * h) := by
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hh2 : ¬ (p ∣ h ^ 2) := by
    rw [sq]
    exact fun hd ↦ (hp_prime.dvd_or_dvd hd).elim hh hh
  have hsq_eq : (p ^ m * h) ^ 2 = p ^ (2 * m) * h ^ 2 := by ring
  have hrank : (mixedHessianPolyOverRat ((p ^ m * h) ^ 2)).rank = n := by
    rw [hsq_eq]
    exact rank_mixedHessianPoly_pow_mul hp hRp (by omega) hh2
  calc 2 * n = 2 * (mixedHessianPolyOverRat ((p ^ m * h) ^ 2)).rank := by rw [hrank]
    _ ≤ polyCommComplexity ((p ^ m * h) ^ 2) :=
        two_mul_rank_mixedHessianPoly_le_polyCommComplexity _
    _ ≤ polyCommComplexity (p ^ m * h) := polyCommComplexity_sq_le _

/-! ### Lemma 8.5: Mixed Hessian bound for rational computations (`main.tex:2421-2449`) -/

/-- Every rational function $g \in F(X, Y)$ admits a trivial $(n, n)$-representation in which Alice
sends $X_1, \dots, X_n$ and Bob sends $Y_1, \dots, Y_n$. -/
noncomputable def trivialRatEvalRepr {F : Type*} [Field F] {n : ℕ}
    (g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) : RatEvalRepr g n n :=
  RatEvalRepr.trivial g

/-- Squaring a rational function does not increase `ratCommComplexity`:
$c_{\mathrm{rat}}(g^2) \le c_{\mathrm{rat}}(g)$ (`main.tex:2569`). -/
theorem ratCommComplexity_sq_le {F : Type*} [Field F] {n : ℕ}
    (g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) :
    ratCommComplexity (g ^ 2) ≤ ratCommComplexity g := by
  rw [le_ratCommComplexity_iff]
  intro r₁ r₂ ⟨rep⟩
  refine ratCommComplexity_le_of_repr ?_
  exact
    { a := rep.a
      b := rep.b
      QNum := rep.QNum ^ 2
      QDen := rep.QDen ^ 2
      den_ne_zero := by rw [map_pow]; exact pow_ne_zero 2 rep.den_ne_zero
      eq_comp := by
        conv_lhs => rw [rep.eq_comp]
        rw [map_pow, map_pow, div_pow] }

private theorem ratPderiv_inlRatHom_inr {F : Type*} [Field F] {n : ℕ}
    (j : Fin n) (x : FractionRing (MvPolynomial (Fin n) F)) :
    ratPderiv (Sum.inr j) (inlRatHom x) = 0 := by
  obtain ⟨⟨num, den⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) F)) x
  have hden_ne : algebraMap (MvPolynomial (Fin n) F)
      (FractionRing (MvPolynomial (Fin n) F)) den.1 ≠ 0 :=
    fun h0 ↦ nonZeroDivisors.ne_zero den.2
      (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hx : x = algebraMap _ _ num / algebraMap _ _ den.1 := eq_div_of_mul_eq hden_ne hsurj
  have hdenK_ne : inlRatHom (algebraMap (MvPolynomial (Fin n) F) _ den.1) ≠ 0 :=
    fun h0 ↦ hden_ne (inlRatHom.injective (h0.trans (map_zero _).symm))
  rw [hx, map_div₀, ratPderiv_div _ _ _ hdenK_ne, inlRatHom_algebraMap, inlRatHom_algebraMap,
    ratPderiv_algebraMap, ratPderiv_algebraMap, pderiv_rename_inl_inr, pderiv_rename_inl_inr]
  simp

private theorem ratPderiv_inrRatHom_inl {F : Type*} [Field F] {n : ℕ}
    (i : Fin n) (y : FractionRing (MvPolynomial (Fin n) F)) :
    ratPderiv (Sum.inl i) (inrRatHom y) = 0 := by
  obtain ⟨⟨num, den⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) F)) y
  have hden_ne : algebraMap (MvPolynomial (Fin n) F)
      (FractionRing (MvPolynomial (Fin n) F)) den.1 ≠ 0 :=
    fun h0 ↦ nonZeroDivisors.ne_zero den.2
      (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hy : y = algebraMap _ _ num / algebraMap _ _ den.1 := eq_div_of_mul_eq hden_ne hsurj
  have hdenK_ne : inrRatHom (algebraMap (MvPolynomial (Fin n) F) _ den.1) ≠ 0 :=
    fun h0 ↦ hden_ne (inrRatHom.injective (h0.trans (map_zero _).symm))
  rw [hy, map_div₀, ratPderiv_div _ _ _ hdenK_ne, inrRatHom_algebraMap, inrRatHom_algebraMap,
    ratPderiv_algebraMap, ratPderiv_algebraMap, pderiv_rename_inr_inl, pderiv_rename_inr_inl]
  simp

private theorem ratPderiv_inlRatHom_inl {F : Type*} [Field F] {n : ℕ}
    (i : Fin n) (x : FractionRing (MvPolynomial (Fin n) F)) :
    ratPderiv (Sum.inl i) (inlRatHom x) = inlRatHom (ratPderiv i x) := by
  obtain ⟨⟨num, den⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) F)) x
  have hden_ne : algebraMap (MvPolynomial (Fin n) F)
      (FractionRing (MvPolynomial (Fin n) F)) den.1 ≠ 0 :=
    fun h0 ↦ nonZeroDivisors.ne_zero den.2
      (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hx : x = algebraMap _ _ num / algebraMap _ _ den.1 := eq_div_of_mul_eq hden_ne hsurj
  have hdenK_ne : inlRatHom (algebraMap (MvPolynomial (Fin n) F) _ den.1) ≠ 0 :=
    fun h0 ↦ hden_ne (inlRatHom.injective (h0.trans (map_zero _).symm))
  rw [hx, map_div₀, ratPderiv_div _ _ _ hdenK_ne, ratPderiv_div _ _ _ hden_ne,
    map_div₀, map_sub, map_mul, map_mul, map_pow, inlRatHom_algebraMap, inlRatHom_algebraMap,
    ratPderiv_algebraMap, ratPderiv_algebraMap, ratPderiv_algebraMap, ratPderiv_algebraMap,
    inlRatHom_algebraMap, inlRatHom_algebraMap, pderiv_rename_inl_inl, pderiv_rename_inl_inl]

private theorem ratPderiv_inrRatHom_inr {F : Type*} [Field F] {n : ℕ}
    (j : Fin n) (y : FractionRing (MvPolynomial (Fin n) F)) :
    ratPderiv (Sum.inr j) (inrRatHom y) = inrRatHom (ratPderiv j y) := by
  obtain ⟨⟨num, den⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) F)) y
  have hden_ne : algebraMap (MvPolynomial (Fin n) F)
      (FractionRing (MvPolynomial (Fin n) F)) den.1 ≠ 0 :=
    fun h0 ↦ nonZeroDivisors.ne_zero den.2
      (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hy : y = algebraMap _ _ num / algebraMap _ _ den.1 := eq_div_of_mul_eq hden_ne hsurj
  have hdenK_ne : inrRatHom (algebraMap (MvPolynomial (Fin n) F) _ den.1) ≠ 0 :=
    fun h0 ↦ hden_ne (inrRatHom.injective (h0.trans (map_zero _).symm))
  rw [hy, map_div₀, ratPderiv_div _ _ _ hdenK_ne, ratPderiv_div _ _ _ hden_ne,
    map_div₀, map_sub, map_mul, map_mul, map_pow, inrRatHom_algebraMap, inrRatHom_algebraMap,
    ratPderiv_algebraMap, ratPderiv_algebraMap, ratPderiv_algebraMap, ratPderiv_algebraMap,
    inrRatHom_algebraMap, inrRatHom_algebraMap, pderiv_rename_inr_inr, pderiv_rename_inr_inr]

private theorem ratPderiv_evalRatTuple {F : Type*} [Field F] {n r₁ r₂ : ℕ}
    (a : Fin r₁ → FractionRing (MvPolynomial (Fin n) F))
    (b : Fin r₂ → FractionRing (MvPolynomial (Fin n) F))
    (k : Fin n ⊕ Fin n) (P : MvPolynomial (Fin r₁ ⊕ Fin r₂) F) :
    ratPderiv k (evalRatTuple a b P) =
      ∑ u : Fin r₁ ⊕ Fin r₂,
        evalRatTuple a b (MvPolynomial.pderiv u P) *
          ratPderiv k (Sum.elim (fun i ↦ inlRatHom (a i)) (fun j ↦ inrRatHom (b j)) u) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : evalRatTuple a b (MvPolynomial.C c) =
        algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
          (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) (MvPolynomial.C c) := by
      rw [evalRatTuple_C, ← MvPolynomial.algebraMap_eq]
      exact IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n ⊕ Fin n) F)
        (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) c
    rw [hc, ratPderiv_algebraMap, MvPolynomial.pderiv_C, map_zero]
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p w hp =>
    have hw : evalRatTuple a b (MvPolynomial.X w) =
        Sum.elim (fun i ↦ inlRatHom (a i)) (fun j ↦ inrRatHom (b j)) w := by
      rcases w with i | j <;> simp
    simp only [map_mul, hw, Derivation.leibniz, smul_eq_mul] at hp ⊢
    rw [hp]
    simp only [MvPolynomial.pderiv_X, Pi.single_apply]
    simp_rw [map_add, add_mul, Finset.sum_add_distrib]
    have h1 :
        (∑ x : Fin r₁ ⊕ Fin r₂,
          evalRatTuple a b
            (p * if w = x then (1 : MvPolynomial (Fin r₁ ⊕ Fin r₂) F) else 0) *
            ratPderiv k (Sum.elim (fun i ↦ inlRatHom (a i)) (fun j ↦ inrRatHom (b j)) x)) =
        evalRatTuple a b p *
          ratPderiv k (Sum.elim (fun i ↦ inlRatHom (a i)) (fun j ↦ inrRatHom (b j)) w) := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro x _ hxw; simp [Ne.symm hxw]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    rw [h1]
    congr 1
    have hx (x : Fin r₁ ⊕ Fin r₂) : evalRatTuple a b (MvPolynomial.X x) =
        Sum.elim (fun i ↦ inlRatHom (a i)) (fun j ↦ inrRatHom (b j)) x := by
      rcases x with i | j <;> simp
    simp_rw [map_mul, hx, mul_assoc, ← Finset.mul_sum]

/-- **Lemma 8.5 (`lem:comm-matrix-rat`, first part)**: for any rational-evaluation representation
$g(X, Y) = Q(a_1(X), \dots, a_{r_1}(X), b_1(Y), \dots, b_{r_2}(Y))$ over a field $F$,
$\mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g) \le \min(r_1, r_2)$ (`main.tex:2426`). -/
theorem rank_mixedHessianRat_le_min_of_repr {F : Type*} [Field F] {n r₁ r₂ : ℕ}
    {g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)} (rep : RatEvalRepr g r₁ r₂) :
    (mixedHessianRat g).rank ≤ min r₁ r₂ := by
  let K := FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)
  let Nval : K := evalRatTuple rep.a rep.b rep.QNum
  let Dval : K := evalRatTuple rep.a rep.b rep.QDen
  have hD_ne : Dval ≠ 0 := rep.den_ne_zero
  -- Coefficient of `∂_{Y_j} b_q` in `∂_{Y_j} g`:
  let CqPoly : Fin r₂ → MvPolynomial (Fin r₁ ⊕ Fin r₂) F := fun q ↦
    rep.QDen * MvPolynomial.pderiv (Sum.inr q) rep.QNum -
      rep.QNum * MvPolynomial.pderiv (Sum.inr q) rep.QDen
  let Hpq : Fin r₁ → Fin r₂ → K := fun p q ↦
    (Dval ^ 2 * evalRatTuple rep.a rep.b (MvPolynomial.pderiv (Sum.inl p) (CqPoly q)) -
      evalRatTuple rep.a rep.b (CqPoly q) *
        (2 * Dval * evalRatTuple rep.a rep.b (MvPolynomial.pderiv (Sum.inl p) rep.QDen))) /
      Dval ^ 4
  let JXK : Matrix (Fin n) (Fin r₁) K := Matrix.of fun i p ↦ inlRatHom (ratPderiv i (rep.a p))
  let JYK : Matrix (Fin n) (Fin r₂) K := Matrix.of fun j q ↦ inrRatHom (ratPderiv j (rep.b q))
  let HK : Matrix (Fin r₁) (Fin r₂) K := Matrix.of Hpq
  have hfact : mixedHessianRat g = JXK * HK * JYKᵀ := by
    ext i j
    simp only [mixedHessianRat_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      JXK, JYK, HK]
    have hY : ratPderiv (Sum.inr j) g =
        ∑ q : Fin r₂, (evalRatTuple rep.a rep.b (CqPoly q) / Dval ^ 2) *
          inrRatHom (ratPderiv j (rep.b q)) := by
      conv_lhs => rw [rep.eq_comp]
      rw [ratPderiv_div (Sum.inr j) Nval Dval hD_ne,
        ratPderiv_evalRatTuple, ratPderiv_evalRatTuple, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ratPderiv_inlRatHom_inr, mul_zero,
        Finset.sum_const_zero, zero_add, ratPderiv_inrRatHom_inr]
      simp only [CqPoly, map_sub, map_mul, Nval, Dval, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [hY, map_sum]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Derivation.leibniz, ratPderiv_inrRatHom_inl, smul_zero, zero_add, smul_eq_mul,
      ratPderiv_div (Sum.inl i) _ _ (pow_ne_zero 2 hD_ne)]
    have hD2_der : ratPderiv (Sum.inl i) (Dval ^ 2) = 2 * Dval * ratPderiv (Sum.inl i) Dval := by
      simp only [sq, Derivation.leibniz, smul_eq_mul]; ring
    rw [hD2_der, ratPderiv_evalRatTuple, ratPderiv_evalRatTuple, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ratPderiv_inrRatHom_inl, mul_zero,
      Finset.sum_const_zero, add_zero, ratPderiv_inlRatHom_inl]
    simp only [Hpq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [mul_div_assoc', div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hfact, le_min_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left JXK (HK * JYKᵀ)).trans (Matrix.rank_le_width JXK)
  · exact (Matrix.rank_mul_le_right (JXK * HK) JYKᵀ).trans (Matrix.rank_le_height JYKᵀ)

/-- **Lemma 8.5 (`lem:comm-matrix-rat`, second part)**: for every rational function $g \in F(X, Y)$
over a field $F$, $c_{\mathrm{rat}}(g) \ge 2 \cdot \mathrm{rank}_{F(X,Y)} \mathsf{H}_{X|Y}(g)$
(`main.tex:2428`). -/
theorem two_mul_rank_mixedHessianRat_le_ratCommComplexity {F : Type*} [Field F] {n : ℕ}
    (g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) :
    2 * (mixedHessianRat g).rank ≤ ratCommComplexity g := by
  rw [le_ratCommComplexity_iff]
  intro r₁ r₂ ⟨rep⟩
  have hmin := rank_mixedHessianRat_le_min_of_repr rep
  omega

/-- Rational analogue of Remark 4.6 used in Theorem 8.6 (`main.tex:2559-2570`): if
$p \in F[X, Y]$ is irreducible over a field $F$ of characteristic zero with $p \nmid R_p$, and
$Q = N / D$ in $F(X, Y)$ satisfies $p \mid N$, $N \neq 0$, $D \neq 0$, and $p \nmid D$, then
$c_{\mathrm{rat}}(Q) \ge c_{\mathrm{rat}}(Q^2) \ge 2n$. -/
theorem ratCommComplexity_div_ge_two_mul_n {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {p N D : MvPolynomial (Fin n ⊕ Fin n) F} (hp : Irreducible p)
    (hRp : ¬ (p ∣ borderedHessianDet p)) (hN0 : N ≠ 0) (hD0 : D ≠ 0)
    (hdvd : p ∣ N) (hndvdD : ¬ (p ∣ D)) :
    2 * n ≤ ratCommComplexity
      (algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
        (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) N / algebraMap _ _ D) := by
  let R := MvPolynomial (Fin n ⊕ Fin n) F
  let K := FractionRing R
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  -- Factor maximal power `p ^ m` out of `N ≠ 0` using `UniqueFactorizationMonoid.factors` in `R`.
  have hex : ∃ (m : ℕ) (a : R), 1 ≤ m ∧ a ≠ 0 ∧ ¬ (p ∣ a) ∧ N = p ^ m * a := by
    classical
    suffices ∀ k : ℕ, ∀ M : R, M ≠ 0 → (UniqueFactorizationMonoid.factors M).card ≤ k →
        p ∣ M → ∃ (m : ℕ) (a : R), 1 ≤ m ∧ a ≠ 0 ∧ ¬ (p ∣ a) ∧ M = p ^ m * a by
      exact this (UniqueFactorizationMonoid.factors N).card N hN0 le_rfl hdvd
    intro k
    induction k with
    | zero =>
      intro M hM0 hcard hpm
      have hunit : IsUnit M := by
        rw [Nat.le_zero, Multiset.card_eq_zero] at hcard
        have ha := UniqueFactorizationMonoid.factors_prod hM0
        rw [hcard, Multiset.prod_zero] at ha
        rcases ha with ⟨u, hu⟩
        rw [← hu, one_mul]
        exact u.isUnit
      exact absurd (isUnit_of_dvd_unit hpm hunit) hp.not_isUnit
    | succ k ih =>
      intro M hM0 hcard ⟨q, hMq⟩
      have hq0 : q ≠ 0 := fun h0 ↦ hM0 (by rw [hMq, h0, mul_zero])
      by_cases hpq : p ∣ q
      · -- `factors M = factors p + factors q` (up to associates), and `factors p` has size 1.
        have hfac_mul := UniqueFactorizationMonoid.factors_mul hp.ne_zero hq0
        rw [← hMq] at hfac_mul
        have hp_card : (UniqueFactorizationMonoid.factors p).card = 1 :=
          UniqueFactorizationMonoid.card_factors_of_irreducible hp
        have hcard_eq : (UniqueFactorizationMonoid.factors M).card =
            1 + (UniqueFactorizationMonoid.factors q).card := by
          have := Multiset.card_eq_card_of_rel hfac_mul
          rw [Multiset.card_add, hp_card] at this
          exact this
        obtain ⟨m', a, hm', ha0, hpa, hqa⟩ := ih q hq0 (by omega) hpq
        refine ⟨m' + 1, a, by omega, ha0, hpa, ?_⟩
        rw [hMq, hqa, pow_succ, mul_assoc, mul_left_comm p]
      · exact ⟨1, q, le_rfl, hq0, hpq, by rw [pow_one, hMq]⟩
  obtain ⟨m, a, hm, ha0, hpa, rfl⟩ := hex
  have hpa2 : ¬ (p ∣ a ^ 2) := by
    rw [sq]; exact fun hd ↦ (hp_prime.dvd_or_dvd hd).elim hpa hpa
  have hpD2 : ¬ (p ∣ D ^ 2) := by
    rw [sq]; exact fun hd ↦ (hp_prime.dvd_or_dvd hd).elim hndvdD hndvdD
  let Q : K := algebraMap R K (p ^ m * a) / algebraMap R K D
  have hQ2 : Q ^ 2 =
      (algebraMap R K p) ^ (2 * m) * (algebraMap R K (a ^ 2) / algebraMap R K (D ^ 2)) := by
    simp only [Q, map_mul, map_pow]
    have hDK : algebraMap R K D ≠ 0 :=
      fun h0 ↦ hD0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
    field_simp [hDK]
    ring
  have hrank : (mixedHessianRat (Q ^ 2)).rank = n := by
    rw [hQ2]
    exact rank_mixedHessianRat_pow_mul_div hp hRp (by omega)
      (pow_ne_zero 2 ha0) (pow_ne_zero 2 hD0) hpa2 hpD2
  calc 2 * n = 2 * (mixedHessianRat (Q ^ 2)).rank := by rw [hrank]
    _ ≤ ratCommComplexity (Q ^ 2) := two_mul_rank_mixedHessianRat_le_ratCommComplexity _
    _ ≤ ratCommComplexity Q := ratCommComplexity_sq_le Q

end Papers.arxiv_2609_17082
